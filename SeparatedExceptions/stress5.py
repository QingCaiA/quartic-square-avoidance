"""Local reproducible distance-five stress test. Use Python 3.11 without -O."""
from families import Family,graph,independent,refute,solve,edge
from random import Random
from collections import Counter,deque
import sys,json
from pathlib import Path
def distance(g,P):
    best=len(g)+1
    for p in P:
        D={p:0};Q=deque([p])
        while Q:
            x=Q.popleft()
            if x in P and x!=p:
                best=min(best,D[x]);break
            for y in g[x]:
                if y not in D:Q.append(y);D[y]=D[x]+1
    return best if best<len(g) else None

def fresh(rng):
    n=rng.choice([2,2,3,3,4,5,6])
    F=Family(n)
    forks=[];ends=[];budget={}
    for p in range(n):
        a,b=rng.choice([(1,0),(1,1),(1,1),(0,1),(0,0),(2,0),(2,0),(0,2)])
        forks.extend([p]*b);ends.extend([p]*a);budget[p]=4-2*(a+b)
    if len(ends)%2:
        x=ends.pop();budget[x]+=2
    rng.shuffle(ends);rng.shuffle(forks)
    def inter(a,b):
        return [F.ordinary() for _ in range(rng.randint(a,b))]
    while ends:
        p=ends.pop();q=ends.pop()
        if forks and rng.randrange(3)==0:
            seq=inter(2,3)
            while forks:
                seq.append(F.fork(forks.pop()))
                if rng.randrange(3):break
                seq.extend(inter(1,2))
            F.line(seq+inter(2,3),(p,q))
        else:F.chain(rng.randint(2,5),p,q)
    while forks:
        a=forks.pop();seq=[F.fork(a)]
        while forks and rng.randrange(5):
            low=0 if a==forks[-1] and len(seq)==1 else 1
            seq+=inter(low,rng.choice([1,1,2,3]))
            a=forks.pop();seq.append(F.fork(a))
        F.line(seq+inter(1,rng.choice([1,2,3])))
    if rng.randrange(3)==0 or not F.E:F.loop(rng.randint(3,5))
    if rng.randrange(6)==0:F.complete()
    G=graph(F.n,F.E)
    def connect(x,y,X,Y):
        if x==y or x in G[y]:return False
        # check all new walks of length < 5 between different planned poor vertices
        def near(x):
            A={}
            Q=[(x,0)];seen={x}
            for v,d in Q:
                if v<n:A[v]=d
                if d==3:continue
                for w in G[v]-seen:Q.append((w,d+1));seen.add(w)
            return A
        a,b=near(x),near(y)
        if any(i!=j and a[i]+b[j]<=3 for i in a for j in b):return False
        X.remove(x);Y.remove(y);F.add(x,y);G[x].add(y);G[y].add(x)
        return True
    L=[i for i in budget for _ in range(budget[i])];R=F.spare
    rng.shuffle(L);rng.shuffle(R)
    for x in L[:]:
        for y in R[:]:
            if connect(x,y,L,R):break
    while len(R)>1:
        x=R[0]
        for y in R[1:]:
            if connect(x,y,R,R):break
        else:R.pop(0)
    return F

def special():
    # E2--O--F--O, with two opposite blanks on both F legs.
    f=Family(3)
    a,b,c,d,e=[f.ordinary() for _ in range(5)]
    f.line([a,b,f.fork(1),c,d,e],(0,2))
    f.chain(4,0,2)
    f.add(b[1][1],c[1][1]);f.add(b[0][1],c[0][1])
    yield f
    # A mixed block on an E2 path, both arms with crossed blanks.
    f=Family(3)
    a,b,c,d,e=[f.ordinary() for _ in range(5)]
    f.line([a,b,f.fork(1),c,f.fork(1),d,e],(0,2))
    f.chain(3,0,2)
    f.add(b[1][1],c[1][1]);f.add(b[0][1],c[0][1])
    yield f
    f=Family(2)
    a,b,c,d,e=[f.ordinary() for _ in range(5)]
    f.line([a,b,c,f.fork(0),d,e],(0,1))
    f.add(a[0][0],c[1][1]);f.add(a[1][1],c[0][1])
    yield f
    # Three contacts in a directed triangle plus a fourth contact.
    f=Family(2);A=f.loop(3);B=f.loop(4)
    for x in A:f.add(0,x[1][1])
    f.add(0,B[0][1][1]);f.add(1,B[2][0][1]);yield f
    f=Family(2);a,b,c=f.loop(3);d,e,v=f.loop(3)
    for x in [*a,b[1],c[0]]:f.add(0,x[1])
    for x in [*e,v[1],d[0]]:f.add(1,x[1])
    f.add(b[0][1],d[1][1]);yield f

def run(N):
    rng=Random(761229)
    stats=Counter();dist=Counter();answers=Counter();two=Counter()
    def test(f):
        L=list(range(f.n));rng.shuffle(L)
        E=sorted(edge(L[x],L[y]) for x,y in f.E)
        try:
            r=solve(f.n,E)
            gap=distance(graph(f.n,E),r['poor'])
            assert gap is None or gap>=5
            if r['avoidable']:
                independent(f.n,E,r)
                stats.update(r["features"]);answers['accept']+=1
                dist[str(gap)]+=1
                if len(r['poor'])==2:two[str(gap)]+=1
            else:
                refute(f.n,E,r)
                answers[r['obstruction']]+=1
        except ValueError as err:
            if 'outside the solver scope' not in str(err):raise
            answers['outside']+=1
        except Exception:
            print(json.dumps(dict(n=f.n,edges=E)))
            raise
    for f in special():
        for _ in range(20):test(f)
    for _ in range(N):test(fresh(rng))
    print("seed 761229, random",N,"targeted",100)
    for k,A in [('outcomes',answers),('features',stats),('positive minimum distance',dist),('positive exactly two',two)]:print(k,sorted(A.items()))
    print("PASS recomputed properness, all rectangles, poor set, distances; all negative witnesses checked by exhaustive opposite-edge mergers")
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions required")
    run(int(sys.argv[1]) if len(sys.argv)>1 else 5000)
