"""Reproducible challenge cases for solve.py; never a premise of the proof."""
from itertools import combinations,product
from collections import Counter
from pathlib import Path
from random import Random
from collections import deque
import json
from solve import solve,graph,edge,squares,cycle_edges

class Family:
    def __init__(self,p=1):
        self.n=p
        self.p=p
        self.E=set()
        self.spare=[]
    def add(self,x,y):
        key=edge(x,y)
        assert x!=y and key not in self.E
        self.E.add(key)
    def ordinary(self):
        a=self.n
        self.n+=4
        for x,y in product([a,a+1],[a+2,a+3]):self.add(x,y)
        self.spare.extend([a+1,a+3])
        return ((a,a+1),(a+2,a+3))
    def complete(self):
        a=self.n
        self.n+=6
        for x,y in product(range(a,a+3),range(a+3,a+6)):self.add(x,y)
        self.spare.extend(range(a,a+6))
        return list(range(a,a+6))
    def fork(self,p):
        a=self.n
        self.n+=2
        self.add(p,a);self.add(p,a+1)
        return ((a,a+1),(a+1,a))
    def line(self,seq,ends=None):
        for x,y in zip(seq,seq[1:]+([] if ends else seq[:1])):
            (a,b),(c,d)=x[1],y[0]
            self.add(a,c);self.add(a,d);self.add(b,c)
        if ends:
            for p,(a,b) in zip(ends,(seq[0][0],seq[-1][1])):
                self.add(p,a);self.add(p,b)
                self.spare.append(a)
        return seq
    def chain(self,m,p,q):
        return self.line([self.ordinary() for _ in range(m)],(p,q))
    def loop(self,m):
        return self.line([self.ordinary() for _ in range(m)])

def generated(rng,tag):
    f=Family(2 if tag.startswith("far") else 1)
    if tag=="plain":f.loop(rng.randrange(3,9))
    elif tag=="path":f.chain(rng.randrange(1,9),0,0)
    elif tag=="one":
        f.line([f.fork(0)]+[f.ordinary() for _ in range(rng.randrange(1,9))])
    elif tag=="two":
        f.line([f.fork(0)]+[f.ordinary() for _ in range(rng.randrange(5))]+[f.fork(0)]+
               [f.ordinary() for _ in range(rng.randrange(1,6))])
    elif tag=="diamond":
        f.line([f.fork(0),f.ordinary(),f.fork(0),f.ordinary()])
    elif tag=="farEnds":
        f.chain(8,0,1);f.chain(9,0,1)
    elif tag in ("farMixed","farOpen"):
        seq=f.chain(15,0,1)
        if tag=="farMixed":f.line([f.fork(0)]+[f.ordinary() for _ in range(rng.randrange(1,6))])
        if rng.randrange(2):f.complete()
        # Keep later random blanks near one end in the separated tests.
        inside={*range(2,18),*range(62,f.n)}
        f.spare=[v for v in f.spare if v in inside]
    if f.p==1 and rng.randrange(3)==0:f.complete()
    rng.shuffle(f.spare)
    deg=sum(0 in e for e in f.E)
    options=[x for x in f.spare if edge(0,x) not in f.E]
    for _ in range(min(len(options),rng.randrange(5-deg))):
        x=options.pop()
        f.spare.remove(x)
        f.add(0,x)
    while len(f.spare)>=2:
        x=f.spare.pop()
        if rng.randrange(5):
            y=f.spare.pop()
            if edge(x,y) not in f.E:f.add(x,y)
    return f

def independent(n,E,ans):
    # Force a second traversal from common-neighbour pairs, independent of
    # the solver's local equality grouping and final ordered-cycle test.
    N=graph(n,E)
    C={edge(x,y):c for x,y,c in ans["colors"]}
    assert set(C)==set(map(tuple,E))
    assert all(len({C[edge(x,y)] for y in A})==len(A) for x,A in enumerate(N))
    assert set(C.values())<=set(range(6))
    P=set(range(n))
    for i,j in combinations(range(n),2):
        shared=N[i]&N[j]
        if len(shared)>=3:P.discard(i);P.discard(j)
        for a,b in combinations(shared,2):
            assert len({C[edge(x,y)] for x,y in product((i,j),(a,b))})<=3
    assert sorted(P)==ans["poor"]

def refute(n,E,ans):
    """Check a rejected witness even with arbitrarily many labels."""
    W=set(ans["witness"])
    assert len(W)<=9
    edges=sorted(edge(i,j) for i,j in E if i in W and j in W)
    N=graph(n,edges)
    C=[(i,j) for i,j in combinations(range(len(edges)),2) if set(edges[i])&set(edges[j])]
    Q=[[edges.index(e) for e in cycle_edges(q)] for q in squares(N)]
    def consistent(k,tags):
        if k==len(Q):return True
        for j in range(2):
            a,b=tags[Q[k][j]],tags[Q[k][j+2]]
            if a==b:return consistent(k+1,tags)
            trial=[a if t==b else t for t in tags]
            if all(trial[i]!=trial[v] for i,v in C) and consistent(k+1,trial):return True
        return False
    assert not consistent(0,list(range(len(edges))))

def run():
    seed=761209
    rng=Random(seed)
    cnt=Counter()
    shape=Counter()
    def test(n,E):
        try:res=solve(n,E)
        except ValueError as err:
            if "outside the solver scope" not in str(err):raise
            cnt["outside_distance"]+=1
            return
        if not res["avoidable"]:
            cnt["reject "+res["obstruction"]]+=1
            refute(n,E,res)
            return
        independent(n,E,res)
        cnt["accepted"]+=1
        for v in res["events"]:
            shape[(v["E"],v["F"],v.get("mixed",0))]+=1
    for s in json.loads(Path(__file__).with_name("finite.json").read_bytes()).values():
        test(s["n"],s["edges"])
    for tag in ("plain","path","one","two","diamond","farEnds","farMixed","farOpen"):
        for _ in range(360):
            f=generated(rng,tag)
            M=list(range(f.n))
            rng.shuffle(M)
            E=sorted(edge(M[x],M[y]) for x,y in f.E)
            try:test(f.n,E)
            except Exception:
                print("Reproduce",tag,json.dumps(dict(n=f.n,edges=E)))
                raise
    # Test the new E+F square and its opposite blank with a forced middle.
    f=Family(2)
    seq=f.chain(15,0,1)
    # Move the fork onto the path just after the third ordinary block.
    left=seq[2][1]; right=seq[3][0]
    for a,b in ((left[0],right[0]),(left[0],right[1]),(left[1],right[0])):f.E.remove(edge(a,b))
    u=f.fork(0)
    for l,r in ((left,u[0]),(u[1],right)):
        f.add(l[0],r[0]);f.add(l[0],r[1]);f.add(l[1],r[0])
    f.add(seq[0][0][0],seq[2][1][1])
    f.add(seq[0][1][1],seq[2][0][1])
    ans=solve(f.n,sorted(f.E))
    assert ans["avoidable"] and len(ans["poor"])==2
    independent(f.n,sorted(f.E),ans)
    print("PASS directed E+F test",f.n,len(f.E))
    print("seed",seed,"random graphs",8*360,"fixed from finite.json",2)
    print("totals",sorted(cnt.items()))
    print("events by (E,F,mixed)",sorted(shape.items()))
    print("PASS independent incidence, poor set and all common-neighbour rectangles")
    print("PASS all rejections checked by opposite-pair closures on at most nine vertices")
    for path in sorted((Path(__file__).with_name("examples")).glob("*.json")):
        D=json.loads(path.read_bytes())
        E=list(map(tuple,D["edges"]))
        verdict=solve(D["n"],E)
        if not verdict["avoidable"]:
            assert path.stem=="G9"
            refute(D["n"],E,verdict)
            print(path.stem,"obstruction",len(verdict["witness"]))
            continue
        independent(D["n"],E,verdict)
        detail=""
        if len(verdict["poor"])==2:
            p,q=verdict["poor"]
            N=graph(D["n"],E)
            dist={p:0}
            todo=deque([p])
            while todo:
                x=todo.popleft()
                for y in N[x]:
                    if y not in dist:
                        dist[y]=dist[x]+1
                        todo.append(y)
            assert dist[q]>=12
            detail="distance "+str(dist[q])
        print(path.stem,"checked",D["n"],"vertices",len(E),"edges",len(set(e[-1] for e in verdict["colors"])),"labels",detail)
if __name__=="__main__":
    if not __debug__:raise RuntimeError("Enable Python assertions")
    run()

