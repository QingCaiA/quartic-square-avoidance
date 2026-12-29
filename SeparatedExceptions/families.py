"""Reproducible challenge cases for solve.py; never a premise of the proof."""
from itertools import combinations,product
from collections import Counter
from pathlib import Path
from random import Random
from collections import deque
import json
from solve5 import solve,graph,edge,squares,cycle_edges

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

