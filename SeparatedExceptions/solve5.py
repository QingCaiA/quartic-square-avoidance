"""Six colours for the R76 distance-five class.

Graph parser, decomposition and blank handling adapted from R76 Six (QingCaiA).

Input is a simple graph {"n": n, "edges": [[0,1], ...]} with vertices 0..n-1.
Algorithmic implementation only. The proof scripts do not invoke this code.
"""
from itertools import combinations,permutations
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
        for _ in range(4):
            seen.update({v for x in seen for v in G[x]})
            need((P&seen)=={p},"Distinct poor vertices at distance below 5 are outside the solver scope")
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
        if ext[a] in P:return endsOrder.get(a,(x,y))
        return (x,y) if x in T[R[ext[a]]] else (y,x)
    stats=Counter()
    events=[]; weak={}; h={}; special={}; Ftab={}; endsOrder={}
    def fix(u,k):
        ensure(u not in h and k in H and k not in [h.get(v) for v in adj[u]],("Bad precolour",u,k,h,adj[u],events))
        h[u]=k
    def avail(u,L=H):
        return L-{h.get(v) for v in adj[u]}
    def requests(W):
        out=[]
        for x in W:
            for y in W:
                for a in (G[x]&G[y])-P:
                    if x!=y and x not in T[R[a]]:
                        ensure(y in T[R[a]],"Missing internal arrow")
                        out.append((x,y))
        return sorted(out)
    contact={}; arrows={}; terminal={}
    for p in poor:
        E=end[p]; F=forks[p]
        W=contact[p]=sorted(x for x in G[p] if p not in T[R[x]])
        move=arrows[p]=requests(W)
        events.append(dict(p=p,E=len(E),F=len(F),contacts=W,arrows=move))
        stats[f"E{len(E)}F{len(F)}"]+=1
        for a in E:terminal[U[a]]=a
        if len(E)==2:
            x,z=map(U.get,E)
            if x==z or z in adj[x]:
                return reject("short terminal path",[p]+[v for i in (x,z) for l in sides[i] for v in group[l]])
    def components(net):
        todo=set(net)
        while todo:
            i=min(todo)
            bit={i:0}; Q=[i];todo.remove(i)
            for a in Q:
                for b in sorted(net[a]):
                    if b in todo:
                        bit[b]=1-bit[a]
                        todo.remove(b);Q.append(b)
                    else:ensure(bit[b]!=bit[a],"Odd circuit")
            yield bit
    # Auxiliary matchings on path ends and on pairs of fork classes.
    spine={u:adj[u]|{R[b] for b in arms[u]} for u in blocks}
    nbr={a:set() for a in fork}
    shared=defaultdict(list)
    for u in blocks:
        for b in arms[u]:nbr[R[b]].add(u)
        if len({R[b] for b in arms[u]})==2:shared[edge(*(R[b] for b in arms[u]))].append(u)
    for a in fork:spine[a]=nbr[a]|{R[b] for b in T[a]-P if R[b] in fork}
    paired={a:set() for a in fork}
    def join(net,a,b):
        net[a].add(b);net[b].add(a)
    paths={}
    for p in poor:
        if len(forks[p])==2:join(paired,*forks[p])
        if len(end[p])==2:
            x,z=map(U.get,end[p])
            paths[x]=set();paths[z]=set()
            join(paths,x,z)
    for (a,b),L in shared.items():
        if len(L)==2:join(paired,a,b)
    route={}
    for x in paths:
        chain=[x];prev=None
        while True:
            child=spine[chain[-1]]-{prev}
            if not child:break
            ensure(len(child)==1 and len(chain)<=len(spine),"Spine not a path")
            prev=chain[-1];chain.append(min(child))
        route[x]=chain
        if chain[-1] in paths:join(paths,x,chain[-1])
    marked={u for B in components(paths) for u,c in B.items() if c==0}
    other={U[a]:U[b] for E in end.values() for a in E for b in E if a!=b and U[a] in marked}
    back=set(other.values())
    switch={route[x][1]:x for x in marked}
    short={x for x in marked if len(route[x])==3 and route[x][-1] in back}
    self3={x for x in short if route[x][-1]==other[x]}
    stats["self3"]=len(self3)
    for x in marked:
        ensure(route[x][1] not in fork,"Terminal adjacent to fork")
        stats["switch-"+("F" if arms[route[x][1]] else "E" if route[x][1] in terminal else "O")]+=1
    delayed=marked | back | {route[x][1] for x in short}
    # Each complementary pair component has at most four external tests.
    tags={}; pairs={}
    for B in components(paired):
        def allowed(a,S):
            return all(S & pairs[b] for u in nbr[a] for v in arms[u] if (b:=R[v]) in pairs)
        candidates=[set(d) for d in combinations(sorted(H),2)]
        L=next(S for S in candidates if all(allowed(a,S if bit==0 else H-S) for a,bit in B.items()))
        for a,bit in B.items():
            pairs[a]=S=L if bit==0 else H-L
            x,y=group[a];l,r=sorted(S)
            Ftab[a]=('I',x,y,l,r)
            tags[x]=l;tags[y]=r
    diamond=set(); mixed=set(); pending=[]
    for (a,b),L in shared.items():
        if len(L)==2:
            stats["diamond"]+=1
            X,Y=L
            for c in (a,b):
                i=minimum({z for z in arms[X] if R[z]==c})
                j=minimum({z for z in arms[Y] if R[z]==c})
                Ftab[c]=('J',i,j,*sorted(pairs[c]))
            for i,u in enumerate(L):
                first=minimum({r for r in sides[u] if R[ext[r]]==a})
                special[u]=(first,Ftab[a][3+i],Ftab[b][3+i],0)
                diamond.add(u)
        elif not (pairs[a]&pairs[b]):
            u=L[0];mixed.add(u);stats["mixed"]+=1
            ban={tags[z] for z in arms[u]}
            for c in (a,b):
                if nbr[c]&switch.keys():ban |= pairs[c]
            special[u]=(0,1,minimum(H-ban))
        else:stats["shared"]+=1
    # Hard two-element lists. Ordinary single-neighbour constraints and
    # star inequalities form alternating paths and even circuits.
    lists={}; extra=[]; fixlater={}
    for u in blocks:
        if arms[u] and u not in diamond|mixed:
            lists[u]=H-set().union(*(pairs[R[z]] for z in arms[u]))
            if len(arms[u])==2:fix(u,minimum(lists.pop(u)))
    for p in poor:
        E=end[p];F=forks[p];W=contact[p];M=arrows[p]
        if len(F)!=1:continue
        a=F[0];D=H-pairs[a]
        if E:
            x=U[E[0]];lists[x]=D
            # Make the terminal-to-tip interior colour 0 if a forced
            # terminal blank is opposite the unique external tip blank.
            if x not in switch:
                w=ordered(opp[E[0]])[1]
                for e in group[E[0]]:
                    for z in G[e]-T[E[0]]:
                        if R[z] not in ext or ext[R[z]] not in group[a]:continue
                        v=ordered(opp[R[z]])[1]
                        if v in G[w]:
                            endsOrder[E[0]]=(minimum(set(group[E[0]])-{e}),e)
                            stats["E+F-tie"]+=1
        elif M:
            (i,j),=M
            ensure(unit(i) not in lists,"Fork-side sender")
            lists[unit(i)]=D
            if unit(j) in lists:extra.append((unit(i),unit(j)))
        elif len(W)==2:
            i,j=map(unit,W)
            if i==j:lists[i]=pairs[a]
            elif i in lists and j in lists:extra.append((i,j))
    for y in switch:
        if not arms[y]:continue
        a=R[arms[y][0]]
        for u in nbr[a]-{y}:
            # The branch needing equality has both tips of both blocks matched.
            if sum(v in G[w] for i in sides[u] for j in sides[y] for v in [ordered(i)[1]] for w in [ordered(j)[1]])==2:
                stats["switch-F-tie"]+=1
                fixlater[y]=u
                lists.pop(y)
    net={u:adj[u]&lists.keys() for u in lists}
    for u,v in extra:join(net,u,v)
    todo=set(lists)
    while todo:
        root=min(todo)
        part=[root];todo.remove(root)
        for u in part:
            for v in sorted(net[u]&todo):part.append(v);todo.remove(v)
        ensure(all(len(net[u])<=2 for u in part),"Bad list graph")
        root=min(part,key=lambda u:len(net[u]))
        order=[root];rest=set(part)-{root}
        while rest:
            v=minimum(net[order[-1]]&rest)
            order.append(v);rest.remove(v)
        # Path or cycle, a 2-list dynamic program
        answers={}
        for u in order:
            row={}
            for k in sorted(lists[u]):
                if u==root:row[(k,k)]=None
                else:
                    for a,b in answers[prev]:
                        if b!=k:row[(a,k)]=a,b
            answers[u]=row;prev=u
        key=next((a,b) for a,b in answers[order[-1]] if a!=b or order[-1] not in net[root])
        for u in reversed(order):
            fix(u,key[1]);key=answers[u][key]
    for y,u in fixlater.items():
        fix(y,h[u] if u not in mixed else special[u][2])
    # Choose remaining contact colours on stars carrying one fork.
    for p in poor:
        F=forks[p]; W=contact[p]
        if len(F)!=1 or not W:continue
        D=H-pairs[F[0]]
        for v in permutations(sorted(D),len(W)):
            f=dict(zip(W,v))
            if any(h.get(unit(x))==f[x] for x in W):continue
            if any(h[unit(x)]!=f[y] for x,y in arrows[p]):continue
            weak.update(f);break
        else:raise RuntimeError("Fork contact clash")
        for x in W:
            if unit(x) not in h:fix(unit(x),minimum(avail(unit(x))-{weak[x]}))

    # Stars with a single terminal and no fork.
    for p in poor:
        if forks[p] or len(end[p])!=1:continue
        e=end[p][0];X=U[e];W=contact[p];M=arrows[p]
        fix(X,minimum(avail(X)))
        if M:
            (i,j),=M
            if unit(i)==X:
                stats["inside-arrow"]+=1
                fix(unit(j),minimum(avail(unit(j))))
                weak[i]=1
                weak[j],w=sorted(H-{h[X],h[unit(j)]})
                special[X]=(0,h[X],w)
            else:
                fix(unit(i),minimum(avail(unit(i))-{h[X]}))
                weak[j]=h[unit(i)]
                weak[i]=minimum(H-{weak[j],h[X]})
                fix(unit(j),minimum(avail(unit(j))))
        else:
            for i in W:
                u=unit(i)
                if u not in h:fix(u,minimum(avail(u)))
                weak[i]=minimum(H-{h[X],h[u]}-{weak.get(j) for j in W})
    # Stars consisting exclusively of contacts.
    for p in poor:
        if forks[p] or end[p]:continue
        W=contact[p];M=arrows[p];A=sorted(set(map(unit,W)))
        sources=sorted({unit(i) for i,j in M})
        if len(sources)<len(M):
            stats["double"]+=1
            (i,j),(a,b)=M
            X,Y,Z=unit(i),unit(j),unit(b)
            fix(Y,minimum(avail(Y)));fix(Z,minimum(avail(Z)-{h[Y]}))
            k,w=sorted(H-{h[Y],h[Z]})
            fix(X,k);special[X]=(0,k,w)
            weak.update({i:h[Y],a:1,j:k,b:w})
            continue
        used=set()
        for u in sources:
            fix(u,minimum(avail(u)-used));used.add(h[u])
        tables={j:h[unit(i)] for i,j in M}
        if not M and len(W)==4:
            fix(A[0],minimum(avail(A[0])));fix(A[1],minimum(avail(A[1])-{h[A[0]]}))
        # A singleton block can wait until its contact label is known.
        for x in W:
            u=unit(x)
            if u not in h and sum(unit(y)==u for y in W)>1:fix(u,minimum(avail(u)))
        for v in permutations(sorted(H),len(W)):
            f=dict(zip(W,v))
            if all(f[y]==k for y,k in tables.items()) and all(f[x]!=h.get(unit(x)) for x in W):
                weak.update(f);break
        else:raise RuntimeError("Contact clash")
        for x in W:
            if unit(x) not in h:fix(unit(x),minimum(avail(unit(x))-{weak[x]}))
    for u in blocks:
        if u not in delayed and u not in special and u not in h:fix(u,minimum(avail(u)))
    # Unmarked ends have at most three forbidden values, counting the
    # earlier unmarked ends linked by a path of two or three blocks.
    ban=defaultdict(set);links=defaultdict(set)
    for x in marked:
        if x in self3:continue
        z=other[x];y=route[x][1]
        if y in back or x in short:
            join(links,z,route[x][-1])
        else:
            ban[z].add(h[y])
            if adj[y]-{x}:ban[z].add(h[minimum(adj[y]-{x})])
    for z in sorted(back-{other[x] for x in self3}):
        fix(z,minimum(avail(z)-ban[z]-{h.get(u) for u in links[z]}))
    for x in sorted(short-self3):
        y=route[x][1]
        fix(y,minimum(avail(y)-{h[other[x]]}))
    def choose_d(x,s,z):
        D=H-{s,h[z]}
        tip=ordered(opp[terminal[x]])[1]
        for v in G[tip]-T[R[tip]]:
            if unit(v) in diamond:
                K=set(special[unit(v)][1:3])
                if s not in K:D &= K
        return minimum(D)
    for x in sorted(marked-self3):
        y=route[x][1];s=h[y]
        side=R[ext[opp[terminal[x]]]]
        v=ordered(opp[terminal[x]])[1]
        d=choose_d(x,s,other[x])
        if adj[y]-{x}:
            b=minimum(adj[y]-{x})
            w=ordered(R[ext[opp[side]]])[1]
            if w in G[v]:
                d=h[b];stats["O-switch"]+=1
        ensure(d!=h[other[x]] and s!=h[other[x]],"Bad terminal pair")
        special[x]=(s,d,1);special[y]=(side,s,0,1)
    for x in sorted(self3):
        y,z=route[x][1:];side=R[ext[opp[terminal[x]]]]
        v=ordered(opp[terminal[x]])[1]
        w=ordered(opp[terminal[z]])[1]
        fix(y,2)
        if w in G[v]:
            S=H-{2}
            for a in sides[y]:
                t=ordered(a)[1]
                for v1 in G[t]-T[a]:
                    b=unit(v1)
                    if b in marked-self3:
                        S={k for k in S if {2,k}&set(special[b])}
            u=minimum(S)
            d,l=sorted(H-{2,u})
            fix(z,l)
        else:
            u=1;fix(z,3);d=choose_d(x,2,z)
        special[x]=(2,d,1);special[y]=(side,2,0,u)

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
        ensure(pool,("Blank conflict",component,events,special,h,weak,Ftab))
        for e in component:C[e]=min(pool)
    verify(G,C)
    return dict(avoidable=True,poor=poor,events=events,features=dict(stats),colors=[[x,y,C[x,y]] for x,y in sorted(C)])

if __name__=="__main__":
    if len(sys.argv)!=2:raise SystemExit("Usage: python solve.py graph.json")
    data=json.loads(Path(sys.argv[1]).read_text(encoding="utf-8-sig"))
    print(json.dumps(solve(data["n"],data["edges"]),ensure_ascii=False,indent=2))

