"""Run the decoder on real hosts, including relabellings and added exterior faces."""
from restore import cut,check,restore,table
from d41 import original,inspect
from audit import E,adj,quads,rim,root
from itertools import product
import json,sys
case=root/'cases'

def maps(t):return json.loads((case/t).read_bytes())
def all_graphs():
    extra=0
    for i,(pos,H,X,T) in enumerate(original()):
        for j,(image,G,n) in enumerate(inspect(H,X,T)):
            yield i,j,G
def decode52():
    count=0
    for (i,j,G),entry in zip(all_graphs(),maps('four.json'),strict=True):
        assert entry['chart']==i and entry['projection']==j and list(map(tuple,entry['edges']))==G
        C=dict(zip(G,entry['four'],strict=True));check(C,4)
        R=cut(G,0,1);assert not quads(adj(R))
        U=set().union(*(f for f in quads(adj(G))if 0 in f or 1 in f))
        W=[sorted(e for e in R if v in e)for v in sorted(U&adj(R).keys())]
        assert all(len(s)==2 for s in W)
        for keep in product(*W):
            out,key=restore(G,1,0,C,q=7,marks=keep)
            assert all(out[e]==C[e]for e in keep)
            assert key['budget']==6
            count+=1
    print('D: 52 minimal projections, actual masks restored',count)

def example():
    s=maps('witness.json')
    for name,b in [('trap',s),('lifted',s['lifted'])]:
        G=list(map(tuple,b['edges']))
        keep=None if name=='trap' else set(map(tuple,b['marks']))
        C={e:k for e,k in zip(G,b.get('old',b['four']),strict=True) if k is not None}
        check(C,4)
        if keep:
            R=cut(G,0,1)
            assert len(quads(adj(R)))==1
        out,k=restore(G,0,1,C,q=7,marks=keep)
        assert json.loads(json.dumps(k))==b['key'] and [out[e]for e in G]==b['repair']
        if keep:
            assert all(out[e]==C[e] for e in keep|{(16,22),(17,22)})
        else:assert out[1,6]!=out[3,8] or out[3,6]!=out[2,8]
        print(name,k)
    # Delete two independent root pairs. A bridge does not create extra faces.
    A=set(map(tuple,s['edges']));B={E(100-u,100-v) for u,v in A}
    G=A|B|{(21,79)}
    def drop(H,x,y):return {e for e in H if x not in e and y not in e}
    H=drop(G,0,1);Y=drop(H,100,99)
    old=dict(zip(map(tuple,s['edges']),s['four'],strict=True))
    old.update({E(100-a,100-b):old[a,b] for a,b in A})
    old[21,79]=8
    check(old,9)
    C={e:old[e] for e in Y}
    d,_=restore(H,100,99,C)
    f,_=restore(G,0,1,d)
    assert f[21,79]==8
    print('Two successive pair deletions restored',len(G),'edges')

def bones():
    count=0
    for p,q in ((6,4),(6,5),(6,6),(5,5)):
        for H in table(p,q)[0].values():
            H={E(-8-5*i,-8-5*j)for i,j in H}
            assert not cut(H,-8,-13)
            C,_=restore(H,-13,-8,{})
            check(C,9);count+=1
    assert count==47
    print('Relabelled skeletons',count)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    decode52();example()
    if '--quick' not in sys.argv:bones()
