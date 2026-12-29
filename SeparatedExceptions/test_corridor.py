"""Generate small cores, search from the core alone, then lift and recheck."""
from corridor import reduce_graph,verify
from families import Family,graph,squares,cycle_edges,edge,refute
from itertools import combinations
from collections import Counter
from pathlib import Path
from random import Random
import json,sys

def find_color(n,E,q,rng,budget):
    # Random order for colours, full domain propagation. An explicit search
    # cap only controls the samples; capped attempts have no negative verdict.
    G=graph(n,E)
    E=[edge(*e) for e in E]
    index={e:i for i,e in enumerate(E)}
    conflict=[(index[edge(x,y)],index[edge(x,z)]) for x,N in enumerate(G) for y,z in combinations(N,2)]
    Q=[[index[e] for e in cycle_edges(Q)] for Q in squares(G)]
    visit=0
    def walk(A):
        nonlocal visit
        visit+=1
        if visit>budget:raise TimeoutError()
        changed=True
        while changed:
            changed=False
            for i,j in conflict:
                if not A[i] or not A[j]:return
                if A[i]&A[j]:
                    if A[i].bit_count()==1:A[j]^=A[i];changed=True
                    elif A[j].bit_count()==1:A[i]^=A[j];changed=True
            for i,j,k,l in Q:
                if not A[i]&A[k] and A[j]!=A[l]:
                    A[j]=A[l]=A[j]&A[l];changed=True
                if not A[j]&A[l] and A[i]!=A[k]:
                    A[i]=A[k]=A[i]&A[k];changed=True
            if 0 in A:return
        B=[i for i,a in enumerate(A) if a.bit_count()>1]
        if not B:return [[*e,a.bit_length()-1] for e,a in zip(E,A)]
        i=min(B,key=lambda i:A[i].bit_count())
        D=[1<<c for c in range(q) if A[i]&(1<<c)]
        rng.shuffle(D)
        for d in D:
            C=A.copy();C[i]=d
            ans=walk(C)
            if ans is not None:return ans
    return walk([(1<<q)-1]*len(E))

def sample(rng):
    f=Family(2)
    kind=rng.randrange(7)
    if kind==0:
        f.chain(rng.randint(3,12),0,1)
        f.loop(rng.randint(3,7));f.complete()
    elif kind==1:
        f.chain(rng.randrange(4,10),0,1);f.add(0,1)
    elif kind==2:
        f.line([f.fork(0)]+[f.ordinary() for _ in range(rng.randrange(5,10))]+[f.fork(1)]+
               [f.ordinary() for _ in range(1,3)])
    elif kind==3:
        f.loop(rng.randrange(4,10));f.complete()
    elif kind==4:
        f.chain(rng.randint(3,9),0,0);f.chain(rng.randint(3,10),1,1)
    elif kind==5:
        # Two poor columns at the same unpaired class.
        a=f.fork(0)
        for z in a[0]:f.add(1,z)
        b=f.fork(0)
        for z in b[0]:f.add(1,z)
        # A repeated poor-column pair creates four common neighbours.
        # Separate the last column instead, sharing only poor vertex 0.
        f.p=3
        p=f.n;f.n+=1
        for z in b[0]:
            f.E.remove(edge(1,z));f.add(p,z)
        L=[a]+[f.ordinary() for _ in range(rng.randrange(5,10))]+[b]
        for u,v in zip(L,L[1:]):
            (i,j),(k,l)=u[1],v[0]
            f.add(i,k);f.add(i,l);f.add(j,k)
        f.spare.extend([a[0][0],b[1][0]])
    else:
        f.chain(rng.randint(5,12),0,1)
        f.complete()
    rng.shuffle(f.spare)
    for p in [0,1]:
        for _ in range(rng.randint(0,4-sum(p in e for e in f.E))):
            if f.spare and edge(p,f.spare[-1]) not in f.E:f.add(p,f.spare.pop())
    while len(f.spare)>1:
        i=f.spare.pop();j=f.spare.pop()
        if edge(i,j) not in f.E and rng.randrange(5):f.add(i,j)
    return f

def run(N,save):
    rng=Random(761230);counts=Counter();lens=Counter()
    saved=False
    for _ in range(N):
        f=sample(rng)
        E=sorted(f.E);n=f.n
        info=reduce_graph(n,E)
        if 'witness' in info:
            refute(n,E,info);counts['alignment-reject']+=1;continue
        if len(info["vertices"])==n:
            counts["unchanged"]+=1;continue
        q=7
        try:c=find_color(n,info["edges"],q,rng,650)
        except TimeoutError:
            counts["capped"]+=1;continue
        if c is None:
            counts["no-core-7"]+=1;continue
        proof=dict(q=q,colors=c)
        ans=reduce_graph(n,E,proof)
        verify(n,E,{edge(x,y):k for x,y,k in ans["colors"]},q)
        counts["lifted"]+=1
        lens.update(info["stats"]["runs"])
        counts["closed"]+=len(info["stats"]["cycles"])
        counts["full"]+=info["stats"]["full"]
        if not saved and len(info["stats"]["runs"])>=2 and len(info['poor'])==2:
            saved=True
            if save:
                dest=Path(__file__).with_name("examples");dest.mkdir(exist_ok=True)
                for name,obj in [('bridge-in',dict(n=n,edges=E)),('bridge-core',info),('bridge-proof',proof),('bridge-out',ans)]:
                    (dest/(name+'.json')).write_text(json.dumps(obj,indent=1),encoding='utf8')
    print("seed 761230, trials",N,"budget 650 nodes per core, q=7")
    print(sorted(counts.items()))
    print("lifted run lengths",sorted(lens.items()))
    print("PASS independent core search and lifts; capped/unchanged cases not counted as lifts")
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    run(int(sys.argv[1]) if len(sys.argv)>1 else 2000,'--save' in sys.argv)

