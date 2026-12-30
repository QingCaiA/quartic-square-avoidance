"""Construct a nine-colouring from a supplied witness. No test for
avoidability is needed. Run this file for a stress test. Vertices and colour
names are integers. The input dictionary contains each unoriented edge once."""
import json,gzip
from itertools import combinations
from collections import Counter,defaultdict
from restore import E,adj,quads,rim,check,restore,root

def choices(f):
    a,b,c,d=rim(f)
    return (a,c),(b,d)

def state(H,F,bits):
    graph={e:set()for e in H}
    for f,i in zip(F,bits,strict=True):
        u,v=choices(f)[i]
        graph[u].add(v);graph[v].add(u)
    forks=[e for e,S in graph.items()if len(S)==3]
    # Each non-isolated connected component has to be a matching.
    owner={};comp=[]
    for a in H:
        if a in owner:continue
        todo=[a];V=set()
        while todo:
            u=todo.pop()
            if u in owner:continue
            if V.intersection(u):return
            V.update(u);owner[u]=len(comp);todo.extend(graph[u])
        comp.append(V)
    return graph,forks,(len(forks),sum(not A for A in graph.values())),owner,comp

def base(H,C,F,pref=None):
    bits=[]
    for f in F:
        good=[i for i,(a,b) in enumerate(choices(f))if C[a]==C[b]]
        i=good[0] if pref is None else pref[f]
        assert i in good
        bits.append(i)
    moves=Counter();start=None
    while True:
        graph,forks,measure,owner,comp=state(H,F,bits)
        if start is None:start=measure
        for j,(f,i) in enumerate(zip(F,bits)):
            sel,alt=choices(f)[i],choices(f)[1-i]
            if any(len(graph[e])>=2 for e in sel) and all(not graph[e] for e in alt):
                bits[j]^=1;moves['free']+=1
                break
        else:
            if not forks:break
            u=min(forks)
            direct=[j for j,f in enumerate(F) if u in rim(f)]
            near=[j for j,f in enumerate(F) if set(u)&set(f) and j not in direct]
            assert len(direct)==3 and len(near)==3
            def improve():
                for j in direct:
                    for k in [None,*near]:
                        new=bits.copy();new[j]^=1
                        if k is not None:new[k]^=1
                        s=state(H,F,new)
                        if s is not None and s[2][0]<measure[0]:
                            moves['single' if k is None else 'double']+=1
                            return new
                raise AssertionError('no repair')
            bits=improve()
        assert state(H,F,bits)[2]<measure
    incident=defaultdict(set)
    for j,B in enumerate(comp):
        for x in B:incident[x].add(j)
    nb=[set().union(*(incident[x]for x in B))-{i}for i,B in enumerate(comp)]
    left=set(range(len(nb)));order=[];degrees=[]
    while left:
        i=min(left,key=lambda j:(len(nb[j]),j))
        assert len(nb[i])<=8
        degrees.append(len(nb[i]));order.append(i)
        left.remove(i)
        for j in nb[i]:nb[j].remove(i)
    colour={}
    for i in reversed(order):
        used={colour[j] for j in nb[i]}
        colour[i]=next(k for k in range(9)if k not in used)
    out={e:colour[j] for e,j in owner.items()}
    check(out,9)
    return out,dict(initial_branches=start[0],moves=dict(moves),groups=len(comp),
                    maximum_removed_degree=max(degrees,default=0))

def compress(C,*,terminal_choices=None):
    """Return (new edge-colour dictionary, diagnostics). The optional preferences
    refer to the terminal graph only and must be supported by C."""
    assert __debug__
    H=sorted(C);A=adj(H)
    assert max(map(len,A.values()),default=0)<=4
    assert all(len(a&b)<=2 for a,b in combinations(A.values(),2))
    check(C,max(C.values(),default=0)+1)
    stack=[]
    while True:
        F=quads(adj(H))
        count=Counter(v for f in F for v in f)
        through=Counter(e for f in F for e in rim(f))
        high=[(u,v) for u,v in H if through[u,v]==3 and count[u]+count[v]>=10]
        if not high:break
        x,y=high[0]
        stack.append((H,x,y))
        H=[e for e in H if x not in e and y not in e]
    out,report=base(H,C,F,terminal_choices)
    report['pairs']=len(stack);report['terminal_edges']=len(H)
    while stack:
        G,x,y=stack.pop()
        out,_=restore(G,x,y,out,9)
    assert set(out)==set(C)
    check(out,9)
    report['used']=len(set(out.values()))
    return out,report

def tests():
    if not __debug__:raise RuntimeError('assertions required')
    assert compress({})[0]=={}
    assert len(compress({(3,6):11,(1,8):503})[0])==2
    example=json.loads((root/'witness.json').read_bytes())
    W=dict(zip(map(tuple,example['edges']),example['four']))
    W.update({(100-v,100-u):i+20 for (u,v),i in list(W.items())});W[21,79]=47
    _,report=compress(W)
    assert report['pairs']==2
    print('Two cores',report)
    data=json.loads(gzip.decompress((root/'TURN11.gz').read_bytes()))
    C={tuple(e):i for e,i in data['initial']}
    P={tuple(f):i for f,i in data['faces']}
    assert set(P)==set(quads(adj(C)))
    F=sorted(P)
    _,_,_,owner,parts=state(sorted(C),F,[P[f]for f in F])
    clique=[owner[tuple(e)] for e in data['representatives']]
    assert len(set(clique))==len(clique)==11
    assert all(parts[i]&parts[j]for i,j in combinations(clique,2))
    out,report=compress(C,terminal_choices=P)
    assert report['initial_branches']==110 and report['pairs']==0
    print('TURN h=11',len(adj(C)),len(C),len(P),len(set(C.values())),report)
    return report

if __name__=='__main__':tests()
