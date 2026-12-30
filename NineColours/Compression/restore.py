"""Apply the finite certificates to a labelled host. Positive palette size,
colours 0,...,q-1. Based on the PAIR13 decoder. No peeling condition.
Local labelling and all retained choices are independent of colour names."""
from audit import E,adj,quads,rim,interface,readplan,verify_word,rooted_key
from itertools import permutations,combinations
from functools import lru_cache
from pathlib import Path
import json,gzip
root=Path(__file__).resolve().parent/'cases'

@lru_cache(maxsize=1)
def table(p,q):
    base,rows=json.loads(gzip.decompress((root/f'set{p}{q}.gz').read_bytes()))
    bones={rooted_key(tuple(map(tuple,h))):tuple(map(tuple,h)) for h in base}
    return bones,{tuple(map(tuple,h)):r for h,r in rows}

@lru_cache(maxsize=4)
def index(p,q,I):
    return {(tuple(w),tuple(map(tuple,t))):v for w,t,v in table(p,q)[1][I]}

def locate(H,x,y):
    N=adj(H);F=quads(N)
    p,q=[sum(i in f for f in F) for i in (x,y)]
    assert p+q>=10 and sum(E(x,y) in rim(f) for f in F)==3
    if p<q:
        p,q=q,p;x,y=y,x
    hull={e for f in F if x in f or y in f for e in rim(f)}
    n=adj(hull)
    keys={x:0,y:1}
    for i in sorted(set(n)-{x,y}):keys[i]=len(keys)
    key=rooted_key({E(keys[u],keys[v])for u,v in hull})
    base=table(p,q)[0][key];B=adj(base)
    A=sorted(B[0]-{1});R=sorted(B[1]-{0}-set(A))
    for left in permutations(sorted(n[x]-{y})):
        for right in permutations(sorted(n[y]-{x}-set(left))):
            f={0:x,1:y,**dict(zip(A,left,strict=True)),**dict(zip(R,right,strict=True))}
            if any(f[v] not in n[f[u]] for u,v in base if u in f and v in f):continue
            for v in sorted(set(B)-f.keys()):
                matches=[i for i in n if i not in f.values() and n[i]=={f[j] for j in B[v]}]
                if not matches:break
                f[v]=min(matches)
            if len(f)==len(n) and {E(f[u],f[v])for u,v in base}==hull:
                rev={v:k for k,v in f.items()}
                I=tuple(sorted(E(rev[u],rev[v]) for u,v in H if u in rev and v in rev))
                assert I in table(p,q)[1]
                return p,q,I,f
    raise ValueError('no compatible rooted template')

def project(N,I,f):
    U=set(f.values());V=adj(I);line,S=interface(V)
    raw={i:N[f[i]]-U for i in S}
    D=[];G=[]
    for a,b in combinations(S,2):
        if V[a]&V[b]:
            for w in raw[a]&raw[b]:D.append((a,b,w,w))
        if b in V[a]:
            for z in raw[a]:
                for w in raw[b]&N[z]:G.append((a,b,z,w))
    slots={i:{}for i in S}
    def reserve(u,z):
        if z not in slots[u]:slots[u][z]=S[u][len(slots[u])]
        return slots[u][z]
    parent={v:v for l in S.values()for v in l}
    for a,b,w,z in D:
        k,h=parent[reserve(a,w)],parent[reserve(b,z)]
        parent={v:(min(k,h) if r in (k,h) else r) for v,r in parent.items()}
    T=tuple(sorted({E(parent[reserve(a,w)],parent[reserve(b,z)]) for a,b,w,z in G}))
    symbols=iter(range(max(N)+1,max(N)+1+len(line)))
    cross={}
    for i in S:
        for z in sorted(raw[i]):reserve(i,z)
        while len(slots[i])<len(S[i]):reserve(i,next(symbols))
        for w,id0 in slots[i].items():
            v=parent[id0]
            assert v not in cross or cross[v]==w
            cross[v]=w
    X=tuple(parent[j+16]for j in range(len(line)))
    return X,T,cross

def cut(H,x,y):
    H=set(H);N=adj(H);F=quads(N)
    assert max(map(len,N.values()))<=4 and all(len(a&b)<=2 for a,b in combinations(N.values(),2))
    assert sum(E(x,y)in rim(f) for f in F)==3 and sum((x in f)+(y in f)for f in F)>=10
    U=set().union(*(f for f in F if x in f or y in f))
    K={u for u in U if len(N[u]&U)==2}
    return {e for e in H if not set(e)&U or len(set(e)&U)==1 and set(e)&K}
def check(C,q):
    assert all(type(a)==int and 0<=a<q for a in C.values())
    N=adj(C)
    assert all(len({C[E(i,j)]for j in L})==len(L)for i,L in N.items())
    for f in quads(N):
        a,b,c,d=rim(f)
        assert C[a]==C[c] or C[b]==C[d]

def restore(H,x,y,C,q=9,marks=None):
    """If supplied, marks is a set of protected edges of R. It must support
    every square of R and use at most one stub per vertex of internal degree 2.
    For q in 7..8 this function requires the chosen word's own budget to fit."""
    assert __debug__ and q>=7
    H=set(H);R=cut(H,x,y);C={e:C[e]for e in R}
    check(C,q)
    N=adj(H);F=quads(N);p,r,I,f=locate(H,x,y)
    X,T,cross=project(N,I,f)
    U=set(f.values());f.update(cross)
    V=adj(I);line,S=interface(V);Z=tuple(zip(line,X))
    def lift(e):return E(f[e[0]],f[e[1]])
    old=set() if marks is None else set(marks)
    assert old<=R
    for face in quads(adj(R)):
        a,b,c,d=rim(face)
        if marks is None:old.update((a,c)if C[a]==C[c]else (b,d))
        assert (C[a]==C[c] and {a,c}<=old) or (C[b]==C[d] and {b,d}<=old)
    idx=0;M=set()
    for i in S:
        if len(S[i])==2:
            group=[e for e in Z if e[0]==i]
            fixed=[e for e in group if lift(e)in old]
            assert len(fixed)<=1
            e=next(iter(fixed),group[0]);M.add(e)
            idx=idx*2+group.index(e)
    word=index(p,r,I)[X,T][idx]
    P,apart=readplan(V,quads(V),Z,T);rims=list(map(rim,P))
    mx,peak=verify_word(rims,apart,set(T)|M,word,Z)
    assert peak<q
    assert {frozenset(map(lift,a))for a in rims}=={frozenset(rim(g))for g in F if set(rim(g))&set(map(lift,I))}
    groups=[]
    for j,a in enumerate(reversed(rims)):
        i=(word>>j)&1
        pair={lift(a[i]),lift(a[i+2])}
        linked=[s for s in groups if s&pair]
        groups=[s for s in groups if not s&pair]+[pair.union(*linked)]
    exterior={e for e in H if not U&set(e)}
    marked=exterior|set(map(lift,M))
    full={e:c for e,c in C.items() if e in marked}
    free=[]
    for block in groups:
        assert len(set().union(*block))==2*len(block)
        used=block&marked
        if used:
            a,=used
            full.update({e:C[a]for e in block})
        else:free.append(block)
    def forbidden(g):
        W=set().union(*g)
        return {m for e,m in full.items() if W&set(e)}
    # Actual degrees and actual pinned colours can only reduce the
    # surviving symbolic cost. A minimum-cost deletion always works.
    ends=[set().union(*b)for b in free]
    oldcost=[len(forbidden(b)) for b in free]
    left=set(range(len(free)));order=[]
    while left:
        scores={i:oldcost[i]+sum(bool(ends[j]&ends[i])for j in left)-1 for i in left}
        i=min(left,key=lambda j:(scores[j],j))
        assert scores[i]<=peak
        order.append(free[i]);left.remove(i)
    order.reverse()
    order.extend([{e}for e in sorted(H-set(full)-set().union(*free))])
    for B in order:
        bad=forbidden(B);n=next(i for i in range(q) if i not in bad)
        full.update({e:n for e in B})
    assert set(full)==H and all(full[e]==C[e]for e in exterior|old)
    check(full,q)
    return full,dict(pair=(p,r),exits=X,outer=T,mask=idx,directions=word,budget=peak,group=mx)
