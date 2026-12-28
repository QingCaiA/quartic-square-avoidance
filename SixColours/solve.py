"""Six colours for the R76 singleton class, with a separated-vertex extension.

Input is a simple graph {"n": n, "edges": [[0,1], ...]} with vertices 0..n-1.
Algorithmic implementation only. The proof scripts do not invoke this code.
"""
from itertools import combinations
from collections import defaultdict,Counter
from pathlib import Path
import sys,json

H=set(range(2,6))
def edge(x,y):
    return (x,y) if x<y else (y,x)

def need(test,msg):
    if not test: raise ValueError(msg)
def ensure(test,msg):
    if not test: raise RuntimeError(msg)
def minimum(S):
    ensure(bool(S),"Empty colour list")
    return min(S)

def graph(n,edges):
    need(type(n)==int and n>=0,"n must be a nonnegative integer")
    G=[set() for _ in range(n)]
    for e in edges:
        need(len(e)==2,"Edges must have two endpoints")
        x,y=e
        need(type(x)==type(y)==int and 0<=x<n and 0<=y<n and x!=y and y not in G[x],"Invalid or repeated edge")
        G[x].add(y); G[y].add(x)
    need(all(len(s)<=4 for s in G),"Degree exceeds four")
    return G

def squares(G):
    for a,N in enumerate(G):
        for b,d in combinations(sorted(N),2):
            if a<b:
                for c in sorted(G[b]&G[d]):
                    if a<c: yield (a,b,c,d)
def cycle_edges(Q):
    return [edge(i,j) for i,j in zip(Q,Q[1:]+Q[:1])]
def verify(G,C):
    ensure(len(C)==sum(map(len,G))//2,"Wrong number of edges")
    for x,N in enumerate(G):
        s={C[edge(x,y)] for y in N}
        ensure(len(s)==len(N) and s<=set(range(6)),"Invalid incidence")
    # Every ordered square is inspected; no diagonal test.
    for x,N in enumerate(G):
        for y in N:
            for z in G[y]-{x}:
                for w in (N&G[z])-{y}:
                    ensure(C[edge(x,y)]==C[edge(z,w)] or C[edge(x,w)]==C[edge(y,z)],("Rainbow",x,y,z,w))

def solve(n,edges):
    G=graph(n,edges)
    common=defaultdict(list)
    for i,N in enumerate(G):
        for pair in combinations(sorted(N),2):common[pair].append(i)
    triples=[{} for _ in G]
    for (x,y),Z in common.items():
        if len(Z)>=3:triples[x][y]=tuple(Z);triples[y][x]=tuple(Z)
    poor=[x for x,t in enumerate(triples) if not t]
    P=set(poor)
    for p in poor:
        seen={p}
        for _ in range(11):
            seen.update({v for x in seen for v in G[x]})
            need((P&seen)=={p},"Distinct poor vertices at distance below 12 are outside the solver scope")
    def reject(tag,U):
        return dict(avoidable=False,poor=poor,obstruction=tag,witness=sorted(set(U)))
    for (x,y),Z in common.items():
        if len(Z)>3:return reject("four common neighbours",[x,y]+Z)
    classes=defaultdict(list)
    for x,t in enumerate(triples):
        if not t:continue
        if len(set(t.values()))>1:return reject("incompatible triples",[x,*t,*G[x]])
        classes[next(iter(t.values()))].append(x)
    T={min(A):set(t) for t,A in classes.items()}
    group={min(A):A for A in classes.values()}
    R={x:a for a,L in group.items() for x in L}
    opp={};fork=set();end=defaultdict(list);forks=defaultdict(list)
    for a,S in T.items():
        q=[b for b,k in Counter(R[x] for x in S-P).items() if k>=2]
        if not q:
            fork.add(a)
            forks[minimum(S&P)].append(a)
        else:
            opp[a]=q[0]
            for p in S&P:end[p].append(a)
    U={a:min(a,b) for a,b in opp.items()}
    blocks=sorted(set(U.values()))
    unit=lambda x: U[R[x]]
    sides={u:(u,opp[u]) for u in blocks}
    ext={a:minimum(T[a]-set(group[b])) for a,b in opp.items() if len(group[a])==2}
    arms=defaultdict(list);adj={u:set() for u in blocks}
    for a,b in ext.items():
        if b in P:continue
        if R[b] in fork:arms[U[a]].append(b)
        else:adj[U[a]].add(unit(b))
    def ordered(a):
        x,y=group[a]
        return (x,y) if ext[a] in P or x in T[R[ext[a]]] else (y,x)
    events=[]; weak={}; h={};special={};avoid5=set();Ftab={}
    def fix(u,k):
        ensure((u not in h or h[u]==k) and k not in [h.get(v) for v in adj[u]] and (k!=5 or u not in avoid5),
               ("Bad precolour",u,k,h,adj[u],events))
        h[u]=k
    def ordinary(u,k,w=1,s=0):
        special[u]=(s,k,w)
    def switch(u,first,s,t,k):
        special[u]=(first,s,t,k)
    def requests(W):
        out=[]
        for x in W:
            for y in W:
                for a in (G[x]&G[y])-P:
                    if x!=y and x not in T[R[a]]:
                        ensure(y in T[R[a]],"Missing internal arrow")
                        out.append((x,y))
        return sorted(out)
    for p in poor:
        E=end[p];F=forks[p]
        W=sorted(x for x in G[p] if p not in T[R[x]])
        move=requests(W)
        touch=sorted(set(map(unit,W)))
        event=dict(p=p,E=len(E),F=len(F),contacts=W,arrows=move)
        events.append(event)
        if len(E)==2:
            x,z=(U[c] for c in E)
            if x==z or z in adj[x]:
                return reject("short terminal path",[p]+[v for i in (x,z) for l in sides[i] for v in group[l]])
            y=minimum(adj[x])
            fix(x,2);fix(y,3);fix(z,4)
            ordinary(x,2,1,5)
            switch(y,R[ext[opp[E[0]]]],5,0,3)
            avoid5.update(adj[y])
        elif E and not F:
            X=U[E[0]];fix(X,2)
            internal=[w for w in W if unit(w)==X]
            if internal:
                weak[internal[0]]=1
                ordinary(X,2,5);avoid5.update(adj[X])
                for v in W:
                    if unit(v)!=X:weak[v]=3;fix(unit(v),4)
            elif move:
                (w,v),=move;weak[w]=3;weak[v]=4
                fix(unit(w),4);fix(unit(v),3)
            else:
                weak.update(zip(W,(3,4)))
                for u in touch:
                    fix(u,minimum({3,4,5}-{weak[x] for x in W if unit(x)==u}-{h.get(v) for v in adj[u]}))
        elif not E and not F:
            double=any(unit(i)==unit(k) for (i,j),(k,l) in combinations(move,2))
            if double:
                (x,y),(i,j)=move
                X,Y,Z=unit(x),unit(y),unit(j)
                fix(X,2);fix(Y,3);fix(Z,4)
                ordinary(Z,4,5);avoid5.update(adj[Z])
                weak.update({x:4,i:5,y:2,j:3})
            else:
                weak.update(zip(W,sorted(H)))
                for x,y in move:fix(unit(x),weak[y])
                for u in sorted(touch,key=lambda v:-sum(unit(x)==v for x in W)):
                    if u not in h:fix(u,minimum(H-{h.get(v) for v in adj[u]}-{weak[x] for x in W if unit(x)==u}))
        else:
            # At least one F class. The p-edge label of an F point is
            # also the colour entering its opposite centre in table I.
            tags={}; near=set()
            for j,a in enumerate(F):
                x,y=group[a]
                tags[x],tags[y]=2+2*j,3+2*j
                Ftab[a]=('I',x,y,tags[x],tags[y])
                for b in T[a]-P:
                    if R[b] not in fork:near.add(unit(b))
            mixed=[u for u in sorted(near) if len({R[b] for b in arms[u]})>1]
            event["mixed"]=len(mixed)
            if len(mixed)==2:
                X,Y=mixed
                for k,a in enumerate(F):
                    x=minimum(set(arms[X])&set(group[a]))
                    y=minimum(set(arms[Y])&set(group[a]))
                    Ftab[a]=('J',x,y,2+2*k,3+2*k)
                for u,c in [(X,2),(Y,3)]:
                    l=minimum({a for a in sides[u] if R[ext[a]]==F[0]})
                    switch(u,l,c,c+2,0)
                continue
            if E:
                X=U[E[0]];fix(X,4)
                M=minimum(adj[X])
                for e in group[E[0]]:
                    for z in G[e]-T[E[0]]:
                        if R[z] in ext and ext[R[z]] in tags and M in adj[unit(z)]:
                            fix(M,tags[ext[R[z]]])
            weak.update(zip(W,(4,5)))
            for u in touch:
                other=[weak[x] for x in W if unit(x)!=u]
                if other:fix(u,other[0])
                elif u in near:fix(u,minimum({4,5}-{weak[x] for x in W}))
                else:fix(u,2)
            for u in sorted(near):
                if u in mixed:
                    w=minimum(H-{tags[b] for b in arms[u]})
                    ordinary(u,1,w)
                elif u not in h:
                    banned={k for b in arms[u] for k in Ftab[R[b]][3:]}
                    fix(u,minimum(H-banned-{h.get(v) for v in adj[u]}))
    for u in blocks:
        if u not in h and u not in special:
            fix(u,minimum(H-{h.get(v) for v in adj[u]}-({5} if u in avoid5 else set())))
    C={}
    def put(x,y,k):
        e=edge(x,y)
        ensure(C.get(e,k)==k,("Mismatched common edge",e,C.get(e),k))
        C[e]=k
    for u in blocks:
        a,b=sides[u]
        if len(group[a])==3:
            for i,x in enumerate(group[a]):
                for j,y in enumerate(group[b]):put(x,y,(0,1,h[u])[(i+j)%3])
            continue
        q=special[u] if u in special else (0,h[u],1)
        if len(q)==3:
            s,k,w=q
            M=[[k,w],[w,s]];l1=l2=(s,k)
        else:
            first,s,t,k=q;a,b=first,opp[first]
            M=[[k,t],[s,k]];l1=(s,t);l2=(t,s)
        for i,x in enumerate(ordered(a)):
            put(x,ext[a],l1[i])
            for j,y in enumerate(ordered(b)):put(x,y,M[i][j])
        for j,y in enumerate(ordered(b)):put(y,ext[b],l2[j])
    for a,(mode,x,y,l,s) in Ftab.items():
        p=minimum(T[a]&P)
        A=minimum({v for v in T[a]-P if x in T[R[v]]})
        B=minimum({v for v in T[a]-P if y in T[R[v]]})
        mat=[[0,s,l],[l,0,s]] if mode=='I' else [[l,1,s],[1,s,l]]
        for i,w in enumerate((x,y)):
            for j,v in enumerate((A,B,p)):put(w,v,mat[i][j])
    for x,f in weak.items():put(x,minimum(G[x]&P),f)
    # Process the remaining matching by equality components. No branch search.
    todo={edge(x,y) for x,N in enumerate(G) for y in N}-set(C)
    ties={e:set() for e in todo}
    allowed={e:set(range(6))-{C[edge(x,y)] for x in e for y in G[x] if edge(x,y) in C} for e in todo}
    for cycle in squares(G):
        r=cycle_edges(cycle); open_edges=[i for i,e in enumerate(r) if e in todo]
        if not open_edges: continue
        j=open_edges[0];a=r[j];b=r[(j+2)%4]
        if C[r[j-1]]==C[r[(j+1)%4]]:continue
        if b in todo:ties[a].add(b);ties[b].add(a)
        else:allowed[a]&={C[b]}
    while todo:
        stack=[todo.pop()];component=set();pool=set(range(6))
        while stack:
            e=stack.pop()
            if e in component:continue
            component.add(e);todo.discard(e);stack.extend(ties[e]);pool&=allowed[e]
        ensure(pool,("Blank conflict",component,events))
        for e in component:C[e]=min(pool)
    verify(G,C)
    return dict(avoidable=True,poor=poor,events=events,colors=[[x,y,C[x,y]] for x,y in sorted(C)])

if __name__=="__main__":
    if len(sys.argv)!=2:raise SystemExit("Usage: python solve.py graph.json")
    data=json.loads(Path(sys.argv[1]).read_text(encoding="utf-8-sig"))
    print(json.dumps(solve(data["n"],data["edges"]),ensure_ascii=False,indent=2))

