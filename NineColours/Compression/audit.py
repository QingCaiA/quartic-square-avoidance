"""Verify direction bits against an independently rebuilt domain.
No imports from the solver, parent audits, or generator. No search for directions."""
from itertools import combinations, product, permutations
from collections import Counter, defaultdict
from pathlib import Path
import gzip, json, sys
root=Path(__file__).resolve().parent
def E(a,b):
    assert a!=b
    return (a,b) if a<b else (b,a)
def adj(H):
    N=defaultdict(set)
    for a,b in H:
        assert a<b and b not in N[a]
        N[a].add(b); N[b].add(a)
    return dict(N)
def square(u,v,w,x):
    # Rotate a cyclic list to its least rotation or reflected rotation.
    f=(u,v,w,x)
    k=f.index(min(f))
    return min(tuple(f[(k+d*i)%4] for i in range(4)) for d in (1,-1))
def quads(N):
    return sorted({square(i,x,j,y) for i,j in combinations(N,2) for x,y in combinations(N[i]&N[j],2)})
def rim(f):
    a,b,c,d=f
    return (E(a,d),E(a,b),E(b,c),E(c,d))
def peel(F):
    through=defaultdict(set)
    for i,r in enumerate(F):
        for e in r: through[e].add(i)
    todo=[next(iter(s)) for s in through.values() if len(s)==1]
    removed=set()
    while todo:
        i=todo.pop()
        if i in removed:continue
        removed.add(i)
        for e in F[i]:
            through[e].remove(i)
            if len(through[e])==1:todo.extend(through[e])
    return len(removed)==len(F)
def rooted_key(H):
    # Identify roots 0,1. Use the membership in their neighbourhoods
    # as three different classes. The remaining independent vertices
    # are sorted by their adjacency to these classes.
    N=adj(H)
    A=N[0]-{1}; B=N[1]-{0}
    first=A|B|{0,1}; far=set(N)-first
    assert all(not (N[v]&far) for v in far)
    best=None
    for w in product(*(permutations(L) for L in (A&B,A-B,B-A))):
        order=(0,1)+sum(w,())
        header=tuple(1 if v in N[u] else 0 for u,v in combinations(order,2))
        tail=tuple(sorted(sum(1<<i for i,u in enumerate(order) if u in N[v]) for v in far))
        now=(len(A&B),header,tail)
        best=now if best is None else min(best,now)
    return best

def skeletal(H,p,q):
    n=adj(H)
    if not all(2<=len(a)<=4 for a in n.values()):return False
    if any(len(i&j)>2 for i,j in combinations(n.values(),2)):return False
    f=[r for r in quads(n) if 0 in r or 1 in r]
    if (sum(0 in r for r in f),sum(1 in r for r in f))!=(p,q):return False
    if sum((0,1) in rim(r) for r in f)!=3:return False
    return {e for r in f for e in rim(r)}==set(H)

def all_roots(p,q):
    # Shared neighbours are chosen first. Enumerate the bijection
    # supporting the root edge. Then fill every angle in a fixed order,
    # requiring a final exact check even for skipped angles.
    A=[2,3,4]
    seen=set()
    for overlap in range(3):
        B=A[:overlap]+list(range(5,8-overlap))
        V={0,1,*A,*B}
        pairs=[(v,i,j) for v,L in [(1,B),(0,A)] for i,j in combinations(L,2)]
        def rec(H,U,k):
            key=(tuple(sorted(H)),k)
            if key in seen:return
            seen.add(key)
            n=adj(H)
            if any(len(a)>4 for a in n.values()):return
            if any(len(a&b)>2 for a,b in combinations(n.values(),2)):return
            if k==len(pairs):
                if skeletal(H,p,q):yield rooted_key(H)
                return
            x,i,j=pairs[k]
            yield from rec(H,U,k+1)
            # At most one completion of an angle is possible. An already
            # present completion is covered by skipping it.
            if len(n[i]&n[j])==2:return
            for z in U|{max(U)+1}:
                if z in (x,i,j):continue
                yield from rec(H|{E(i,z),E(j,z)},U|{z},k+1)
        for L in permutations(B):
            if any(a==b for a,b in zip(A,L)):continue
            H={(0,1)}|{(0,i) for i in A}|{(1,j) for j in B}|{E(a,b) for a,b in zip(A,L)}
            yield from rec(H,V,0)

def check_roots(bases,p,q):
    assert all(skeletal(h,p,q) and all(0<=v<16 for e in h for v in e) for h in bases)
    covered={rooted_key(h) for h in bases}
    assert len(covered)==len(bases) and covered==set(all_roots(p,q))
    return len(covered)


def induced(p,q,bases):
    seen=set()
    for hs in bases:
        base=set(hs)
        N=adj(base)
        V=sorted(a for a in N if len(N[a])<4)
        pairs=sorted(set(combinations(V,2))-base)
        space={a:4-len(N[a])for a in V}
        def go(i,added):
            if i==len(pairs):
                yield tuple(sorted(base|added))
                return
            yield from go(i+1,added)
            u,v=pairs[i]
            if space[u] and space[v]:
                space[u]-=1; space[v]-=1
                yield from go(i+1,added|{(u,v)})
                space[u]+=1; space[v]+=1
        for H in go(0,set()):
            if H in seen:continue
            seen.add(H);R=adj(H)
            if any(len(R[u]&R[v])>=3 for u,v in combinations(R,2)):continue
            F=quads(R)
            if tuple(sum(a in f for f in F) for a in (0,1))!=(p,q):continue
            assert all(2<=len(J)<=4 for J in R.values())
            assert all(len(R[u])+len(R[v])>=5 for u,v in H)
            yield H,R,F

def interface(N):
    # Each exit has a temporary number. Keys of equality classes are the least numbers.
    line=[v for v in sorted(N) for _ in range(4-len(N[v]))]
    return line, {v:tuple(16+i for i,a in enumerate(line) if a==v) for v in sorted(set(line))}
def expected(H,N,F):
    line,S=interface(N)
    # Vacant ordered spots, first for corners, then for transversal edges.
    C=[(u,w,v) for u,v in combinations(S,2) if len(N[u]&N[v])==1
       for w in N[u]&N[v] if w>=2]
    B=[(a,b) for a,b in H if a in S and b in S]
    fv=Counter(x for f in F for x in f);fe=Counter(e for f in F for e in rim(f))
    capsV={v:6-fv[v] for v in N}; capsE={e:3-fe[e] for e in H}
    assert min(capsV.values())>=0 and min(capsE.values())>=0
    seen=set()
    def project(links,cross):
        # connected components of forced equalities
        link=defaultdict(set)
        for a,b in links.values():link[a].add(b);link[b].add(a)
        d={}
        for a in range(16,16+len(line)):
            if a in d:continue
            stack=[a]
            while stack:
                b=stack.pop()
                if b not in d:d[b]=a;stack.extend(link[b])
        code=tuple(d[i+16] for i in range(len(line)))
        W=defaultdict(set)
        for u,z in zip(line,code):
            if u in W[z]:return
            W[z].add(u)
        T=set()
        for a,b in cross.values():
            if d[a]==d[b]:return
            T.add(E(d[a],d[b]))
        key=(code,tuple(sorted(T)))
        if key in seen:return
        for z,L in W.items():
            if len(L)>4 or len(L)==4 and any(z in e for e in T):return
            if any(len(N[a]&L)>2 for a in N):return
        # Exactly the indicated corners and transverse edges must be visible.
        angles=Counter(E(u,v) for L in W.values() for u,v in combinations(L,2) if N[u]&N[v])
        if len(angles)!=len(links) or any(angles[p]!=1 for p in links):return
        touch=Counter()
        for z,w in T:
            for a,b in product(W[z],W[w]):
                if a in N[b]:
                    if len(W[z]&N[b])>1 or len(W[w]&N[a])>1:return
                    touch[E(a,b)]+=1
        if len(touch)!=len(cross) or any(touch[p]!=1 for p in cross):return
        seen.add(key)
        yield key
    P=C+B
    def visit(i,used,joins,bridges):
        if i==len(P):
            yield from project(joins,bridges)
            return
        verts=P[i];u,v=verts[0],verts[-1]
        yield from visit(i+1,used,joins,bridges)
        if any(not capsV[x]for x in verts):return
        es=[E(x,y)for x,y in zip(verts,verts[1:])]
        if any(not capsE[e]for e in es):return
        for e in es:capsE[e]-=1
        for a in verts:capsV[a]-=1
        book=joins if i<len(C) else bridges
        for x in S[u] if u in used else S[u][:1]:
            for y in S[v] if v in used else S[v][:1]:
                book[u,v]=(x,y)
                yield from visit(i+1,used|{u,v},joins,bridges)
        book.pop((u,v))
        for a in verts:capsV[a]+=1
        for e in es:capsE[e]+=1
    yield from visit(0,set(),{},{})

def readplan(N,F,Z,T):
    # Construct all relevant boundary squares by their interior paths.
    exits=defaultdict(set);W=defaultdict(set)
    for v,z in Z:
        exits[v].add(z);W[z].add(v)
    D=[];G=[]
    for u,v in combinations(exits,2):
        for m in N[u]&N[v]:
            for z in exits[u]&exits[v]:D.append(square(u,m,v,z))
        if u in N[v]:
            for z,w in product(exits[u],exits[v]):
                if z!=w and E(z,w) in T:G.append(square(u,v,w,z))
    Q=sorted(G)+sorted(D)+F
    # Compute the conservative inequalities by a separate implementation.
    outer={a:{v for p in T if a in p for v in p if v!=a} for a in W}
    apart=set(T)
    for a,b in combinations(W,2):
        merged=W[a]|W[b]
        if W[a]&W[b] or len(merged)>4 or len(merged)==4 and (outer[a]or outer[b]):
            apart.add(E(a,b))
        if any(N[i]&N[j] for i,j in product(W[a],W[b])):apart.add(E(a,b))
        if any(len(N[h]&merged)>=2 for z in outer[a]&outer[b] for h in W[z]):apart.add(E(a,b))
    return Q,apart

def verify_word(rims,apart,pins,word,Z):
    # No word search. Take the connected components of the specified equalities.
    assert type(word)==int and 0<=word<1<<len(rims)
    nbr={p:[]for p in pins}
    for j,r in enumerate(reversed(rims)):
        i=(word>>j)&1
        a,b=r[i],r[2+i]
        nbr.setdefault(a,[]).append(b);nbr.setdefault(b,[]).append(a)
    busy={};maximum=1; free=[]
    while nbr:
        stack=[next(iter(nbr))]
        old=None;inside=set();out=[];m=0
        while stack:
            e=stack.pop()
            if e not in nbr:continue
            stack.extend(nbr.pop(e))
            m+=1
            if e in pins:
                assert old is None
                old=e
            for v in e:
                if v<16:
                    assert v not in inside
                    inside.add(v)
                else:out.append(v)
        if old is None:
            assert m<=32
            maximum=max(maximum,m)
            for x,y in combinations(out,2):assert x!=y and E(x,y) in apart
            free.append((inside,out))
        else:
            assert len(out)==sum(v>=16 for v in old)
            for v in inside:
                for previous in busy.get(v,()):
                    common=set(previous)&set(old)
                    assert len(common)==1
                    a,b=(set(previous)|set(old))-common
                    assert min(a,b)<16 or E(a,b) in apart
                busy.setdefault(v,[]).append(old)

    # Greedy deletion in reverse. An unnamed incidence at an outer
    # symbol z costs at most one extra label. T edges internal to
    # the set of ends are subtracted at both ends and included once.
    demands=[]; hit=[]
    for U,W in free:
        ends=U.union(W)
        old={e for i in U for e in busy.get(i,())}
        old.update(e for e in pins if e[0]<16 and e[1] in W)
        internal={e for e in pins if set(e)<=set(W)}
        old.update(internal)
        demand=len(old)
        for z in W:
            # Deduct other already counted T sources if their opposite
            # ends can be proved distinct from all those deducted here.
            others={v for e in internal if z in e for v in e if v!=z}
            for src in sorted(old):
                if src[0]<16 or z not in src or src in internal:continue
                y,=set(src)-{z}
                if all(y!=w and E(y,w) in apart for w in others):others.add(y)
            available=4-sum(v==z for u,v in Z)-len(others)
            # A negative remainder would prove the chart unrealizable:
            # the ends in W have already passed all distinctness checks.
            demand+=max(available,0)
        demands.append(demand);hit.append(ends)
    weights=[n+sum(not v.isdisjoint(h) for h in hit)-1 for n,v in zip(demands,hit)]
    peak=6
    for _ in hit:
        c=min(weights)
        i=weights.index(c);weights[i]=999
        peak=max(peak,c)
        for j in range(len(weights)):
            if not hit[i].isdisjoint(hit[j]):weights[j]-=1
    assert peak<=8,(Z,pins,word,demands)
    return maximum,peak

def solve(t):
    p,q=map(int,t)
    bases,data=json.loads(gzip.decompress((root/'cases'/('set'+t+'.gz')).read_bytes()))
    bases=[tuple(map(tuple,h)) for h in bases]
    val={tuple(map(tuple,h)):r for h,r in data}
    assert len(val)==len(data)
    cnt=Counter();mx=Counter();charges=Counter();layers=Counter()
    cnt['roots']=check_roots(bases,p,q)
    print(t,'independent roots',cnt['roots'],flush=True)
    for H,N,F in induced(p,q,bases):
        cnt['inside']+=1
        frame=[rim(f) for f in F if 0 in f or 1 in f]
        phase='skeleton' if not peel(frame) else 'inside' if not peel(list(map(rim,F))) else ''
        line,slots=interface(N)
        rows=val.pop(H)
        table={(tuple(X),tuple(map(tuple,T))):words for X,T,words in rows}
        assert len(table)==len(rows)
        for k in expected(H,N,F):
            word=table.pop(k)
            X,T=k;Z=tuple(zip(line,X,strict=True))
            Q,apart=readplan(N,F,Z,T)
            rims=list(map(rim,Q))
            assert len(rims)==len(set(rims))
            layer=phase or ('open' if peel(rims) else 'last')
            layers[layer]+=1
            cnt['records']+=1
            choices=[tuple(e for e in Z if e[0]==u) for u in slots if len(slots[u])==2]
            for chosen,w in zip(product(*choices),word,strict=True):
                maximum,cost=verify_word(rims,apart,set(T)|set(chosen),w,Z)
                mx[maximum]+=1;cnt['marks']+=1;charges[cost]+=1
        assert not table,(t,H,next(iter(table)))
    assert not val
    print(t,dict(cnt),'charges',dict(charges),flush=True)
    return dict(counts=dict(cnt),maxima=dict(mx),charges=dict(charges),layer=dict(layers))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    logs={t:solve(t) for t in [a for a in sys.argv[1:] if not a.startswith('--')]or ('64','66','65','55')}
    summary=root/'cases'/'checks.json'
    if '--record' in sys.argv:summary.write_text(json.dumps(logs,indent=1),encoding='utf8')
    elif summary.exists():
        old=json.loads(summary.read_bytes())
        assert all(old[t]==json.loads(json.dumps(v)) for t,v in logs.items())
