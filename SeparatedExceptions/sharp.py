"""Connected sharp examples, all marked vertices on squares, exact minimum distance."""
import json,sys
from pathlib import Path
from itertools import combinations
from collections import deque
from families import Family,edge,graph,solve,squares,independent,refute
from test_corridor import find_color,verify,Random

root=Path(__file__).with_name('examples')
def witness(which,m,d):
    assert which in (9,13) and m>=2 and d>=5
    f=Family(which)
    for x,y in json.loads((root/f'G{which}.json').read_bytes())['edges']:f.add(x,y)
    p=which-1;u=0 if which==9 else 1
    P=[p]
    for i in range(1,m):
        r=d-2 if i==1 else d-1
        for k in ([3] if r%2 else [])+[2]*((r-3*(r%2))//2):
            A=f.complete()
            f.add(u,A[0]);u=A[3] if k==2 else A[1]
        q=f.n;f.n+=1
        f.line([f.fork(q),f.ordinary()])
        f.add(u,q);u=q
        P.append(q)
    return dict(n=f.n,edges=sorted(f.E)),P

def run():
    rng=Random(761231)
    for m in (2,3,5):
        for d in range(5,13):
            for k in (9,13):
                D,P=witness(k,m,d)
                n=D["n"];E=D["edges"];N=graph(n,E)
                sq={i for Q in squares(N) for i in Q}
                assert set(P)<=sq
                for i,x in enumerate(P):
                    L={x:0};todo=deque([x])
                    while todo:
                        a=todo.popleft()
                        for b in N[a]-L.keys():L[b]=L[a]+1;todo.append(b)
                    assert len(L)==n and all(L[y]==abs(i-j)*d for j,y in enumerate(P))
                res=solve(n,E)
                assert res['poor']==P
                if k==9:
                    assert not res["avoidable"] and set(res['witness'])==set(range(9))
                    refute(n,E,res)
                else:independent(n,E,res)
    D=json.loads((root/'G9.json').read_bytes())
    for i in range(9):
        E=[e for e in D['edges'] if i not in e]
        c=find_color(9,E,4,rng,100000)
        verify(9,E,{edge(x,y):k for x,y,k in c},4)
    W=json.loads(Path(__file__).with_name("eight.json").read_bytes())
    for i,j in combinations(range(8),2):
        E=[e for e in W['edges'] if i not in e and j not in e]
        c=W['delete'][f'{i}-{j}']
        verify(8,E,{edge(x,y):k for x,y,k in c},4)
    print("PASS 48 connected examples at distances 5..12, counts 2, 3, 5; all poor vertices on squares")
    print("PASS all nine vertex deletions of PinNine and 28 two-vertex deletions of Eight")
    print("Lower bound for G13 uses the upstream Lean proof OnRing.noFive; numerical tests here check the upper bound")
if __name__=="__main__":
    if not __debug__:raise RuntimeError("Assertions required")
    if len(sys.argv)==4:print(json.dumps(witness(*map(int,sys.argv[1:]))[0],indent=2))
    else:run()
