"""Colour-preserving deletion and lifting for q >= 7. Uses only local data.

python corridor.py graph.json             -> core on original vertex numbers
python corridor.py graph.json core.json  -> lift {q, colors:[[x,y,colour],...]}
"""
from solve5 import graph,edge,squares,cycle_edges,need,ensure,minimum,combinations,Counter,defaultdict
import json,sys
from pathlib import Path

def verify(n,E,C,q):
    G=graph(n,E)
    ensure(set(C)=={edge(*e) for e in E},"Colouring domain mismatch")
    for x,N in enumerate(G):
        A={C[edge(x,y)] for y in N}
        ensure(len(A)==len(N) and all(type(c)==int and 0<=c<q for c in A),"Bad incidence")
        for y,z in combinations(N,2):
            for w in (G[y]&G[z])-{x}:
                ensure(len({C[edge(x,y)],C[edge(x,z)],C[edge(w,y)],C[edge(w,z)]})<=3,"Rainbow rectangle")

def pathpairs(A,B,m,H):
    # A length (m-1) walk in the line graph of the palette's complete graph.
    L=[A]
    while m>3:
        A={min(A),minimum(H-A-B)}
        L.append(A);m-=1
    L.append({min(A&B),minimum(H-A-B)} if A&B else {min(A),min(B)})
    return L+[B]

def reduce_graph(n,edges,certificate=None):
    G=graph(n,edges)
    P=set(range(n))
    triple={}
    pairs=defaultdict(list)
    for z,N in enumerate(G):
        for x,y in combinations(sorted(N),2):pairs[x,y].append(z)
    for (x,y),A in pairs.items():
        if len(A)>3:return dict(avoidable=False,witness=[x,y]+A)
        if len(A)==3:
            for i,j in ((x,y),(y,x)):
                if i in triple and triple[i][0]!=A:
                    return dict(avoidable=False,witness=sorted({i,j,triple[i][1],*G[i]}))
                triple[i]=A,j
                P.discard(i)
    classes=defaultdict(list)
    for x,(L,j) in triple.items():classes[tuple(L)].append(x)
    T={min(A):set(t) for t,A in classes.items()}
    group={min(A):sorted(A) for A in classes.values()}
    R={x:a for a,L in group.items() for x in L}
    opp={}
    for a,S in T.items():
        for b,k in Counter(R[x] for x in S-P).items():
            if k>=2:opp[a]=b
    U={a:min(a,b) for a,b in opp.items()}
    O={u for u in U.values() if len(group[u])==2}
    K=set(U.values())-O
    sides={u:(u,opp[u]) for u in K|O}
    vertices={u:set(group[u]+group[opp[u]]) for u in K|O}
    white={u for u in K|O if all(not (G[v]&P) for v in vertices[u])}
    ext={a:minimum(T[a]-set(group[b])) for a,b in opp.items() if len(group[a])==2}
    def neighbor(a):return U.get(R.get(ext[a]))
    eligible={u for u in O&white if all(neighbor(a) in O for a in sides[u])}
    adj={u:{neighbor(a) for a in sides[u]} for u in eligible}
    def ordered(a):
        x,y=group[a]
        return (x,y) if x in T[R[ext[a]]] else (y,x)
    def toward(u,v):return next(a for a in sides[u] if neighbor(a)==v)
    todo=set(eligible);paths=[];cycles=[];stubs=set()
    while todo:
        first=min(todo);part=[first];todo.remove(first)
        for u in part:
            for v in sorted(adj[u]&todo):part.append(v);todo.remove(v)
        starts=sorted(u for u in part if adj[u]-eligible)
        if not starts:
            cycles.append(sorted(part));continue
        if len(part)<3:continue
        x=starts[0];left=minimum(adj[x]-eligible)
        line=[left,x]
        while line[-1] in eligible:line.append(minimum(adj[line[-1]]-{line[-2]}))
        if len(part)==3 and left==line[-1]:continue
        paths.append(line)
        stubs.update(group[toward(line[1],line[0])])
        stubs.update(group[toward(line[-2],line[-1])])
    removed=(K&white)|{u for L in paths for u in L[1:-1]}|{u for L in cycles for u in L}
    drop={x for u in removed for x in vertices[u]}
    S=(set(range(n))-drop)|stubs
    E=sorted(edge(i,j) for i,j in edges if i in S and j in S)
    ensure(len(S)<=65*len(P),"Size estimate")
    inside=graph(n,E)
    # Check the stronger radius claim with original poor vertices as roots.
    D=set(P)
    for _ in range(5):D|={z for x in D for z in inside[x]}
    ensure(S<=D,("Radius estimate",S-D))
    stats=dict(runs=[len(L)-2 for L in paths],cycles=list(map(len,cycles)),full=len(K&white))
    info=dict(n=n,vertices=sorted(S),poor=sorted(P),edges=E,stats=stats)
    if certificate is None:return info
    q=certificate["q"];need(type(q)==int and q>=7,"Need at least seven available colours")
    H=set(range(q))
    C={edge(i,j):k for i,j,k in certificate["colors"]}
    verify(n,E,C,q)
    # Delete all blank edges incident with a reworked block.
    for i,j in E:
        if i in drop or j in drop:
            if j not in T[R[i]] and i not in T[R[j]]:del C[i,j]
    def put(i,j,c):
        e=edge(i,j)
        ensure(j in G[i] and C.get(e,c)==c,("Boundary changed",i,j,c))
        C[e]=c
    def tile(a,s,t,u,same):
        b=opp[a];M=[[t,u],[u,s]] if same else [[u,t],[s,u]]
        for i,x in enumerate(ordered(a)):
            put(x,ext[a],(s,t)[i])
            for j,y in enumerate(ordered(b)):put(x,y,M[i][j])
        for j,y in enumerate(ordered(b)):put(y,ext[b],((s,t) if same else (t,s))[j])
    def read(y,l):
        a=toward(y,l)
        i,j=ordered(a);z=ext[a]
        return {C[edge(i,z)],C[edge(j,z)]},C[edge(i,z)],{C[edge(z,v)] for v in T[R[z]]}
    for L in paths:
        X,s,A=read(L[1],L[0]);Y,t,B=read(L[-2],L[-1])
        m=len(L)-2
        pairs=pathpairs(X,Y,m,H)
        seam=[s]+[minimum(x&y) for x,y in zip(pairs,pairs[1:])]+[t]
        for j,D in enumerate(pairs):
            w=minimum(H-D-A-(pairs[j+1] if j+1<m else B))
            i=seam[j];v=minimum(D-{i})
            tile(toward(L[j+1],L[j]),i,v,w,i==seam[j+1])
            A=D|{w}
    for part in cycles:
        h={}
        for u in part:
            h[u]=minimum({2,3,4}-{h.get(y) for y in adj[u]})
            tile(u,0,h[u],1,True)
    for u in K&white:
        for i,x in enumerate(group[u]):
            for j,y in enumerate(group[opp[u]]):put(x,y,(i+j)%3)
    blanks={edge(i,j) for i,j in edges}-C.keys()
    ties={e:set() for e in blanks}
    allowed={e:H-{C[edge(x,y)] for x in e for y in G[x] if edge(x,y) in C} for e in blanks}
    for Q in squares(G):
        B=cycle_edges(Q)
        for i,a in enumerate(B):
            if a not in blanks:continue
            b=B[(i+2)%4]
            if C[B[i-1]]==C[B[(i+1)%4]]:continue
            if b in blanks:ties[a].add(b);ties[b].add(a)
            else:allowed[a]&={C[b]}
    while blanks:
        Q=[blanks.pop()];pool=set(H)
        for e in Q:
            pool&=allowed[e]
            for b in ties[e]&blanks:blanks.remove(b);Q.append(b)
        k=minimum(pool)
        for i,j in Q:put(i,j,k)
    verify(n,edges,C,q)
    return dict(q=q,colors=[[*e,C[e]] for e in sorted(C)],stats=stats)

if __name__=='__main__':
    def load(s):return json.loads(Path(s).read_text(encoding="utf-8-sig"))
    raw=load(sys.argv[1])
    ans=reduce_graph(raw["n"],raw["edges"],load(sys.argv[2]) if len(sys.argv)>2 else None)
    print(json.dumps(ans,ensure_ascii=False,indent=2))
