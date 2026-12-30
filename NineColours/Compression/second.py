"""Independent tests of the finite side results. Uses the saved full graphs,
not markers.py or the old result of a colouring search."""
from itertools import product,combinations
from collections import Counter,defaultdict
from pathlib import Path
import json,sys
root=Path(__file__).resolve().parent/'cases'
def read(f):return json.loads((root/f).read_bytes())
def edge(i,j):return (i,j) if i<j else (j,i)
def squares(E):
    nb=defaultdict(set)
    for i,j in E:
        assert i<j and j not in nb[i]
        nb[i].add(j);nb[j].add(i)
    assert all(len(x)<=4 for x in nb.values())
    assert not any(len(x&y)>2 for x,y in combinations(nb.values(),2))
    return [((edge(a,b),edge(c,d)),(edge(b,c),edge(d,a))) for a in sorted(nb)
            for b in sorted(nb[a]) if a<b for c in sorted(nb[b]) if a<c
            for d in sorted(nb[c]) if b<d and a in nb[d]]
def colour(E,c,q):
    C={e:w for e,w in zip(E,c,strict=True) if w is not None}
    assert all(0<=i<q for i in C.values())
    for a,b in combinations(C,2):
        if set(a)&set(b):assert C[a]!=C[b]
    for F in squares(C):assert any(C[a]==C[b] for a,b in F)
    return C
def mark_lists(old,pinned=None):
    # Assign a canonical colour to the chosen pair immediately.
    if pinned is None:pinned={}
    if not old:
        yield pinned;return
    for e,f in old[0]:
        for u in range(2+max(pinned.values(),default=-1)):
            if pinned.get(e,u)!=u or pinned.get(f,u)!=u:continue
            if any(w==u and r not in (e,f) and set(r)&set(e+f) for r,w in pinned.items()):continue
            yield from mark_lists(old[1:],{**pinned,e:u,f:u})
def fan(new,x):
    groups=[]
    for F in new:
        for e,f in F:
            assert (x in e)!=(x in f)
    for angles in product(*new):
        D=defaultdict(set)
        for a,b in angles:
            if x in b:a,b=b,a
            D[a].update((a,b))
        if sum(map(len,D.values()))!=len(set.union(*D.values())):raise AssertionError('leg overlap')
        if all(len(set().union(*block))==2*len(block) for block in D.values()):
            groups.append([(set().union(*block),block) for block in D.values()])
    return groups
def extend(options,pin):
    busy=defaultdict(set)
    for e,m in pin.items():busy[m].update(e)
    for data in options:
        seen=set()
        for S,B in data:
            old={pin[e]for e in B if e in pin}
            if not old:continue
            if len(old)!=1:break
            m,=old
            if m in seen:break
            if any(busy[m].intersection(e) for e in B if e not in pin):break
            seen.add(m)
        else:return True
    return False
def verify_marks():
    rows=read('markers.json')['rows'];allgraphs=read('four.json')
    tally=Counter(); assert len(rows)==len(allgraphs)==52
    for obj,(i,j,*counts) in zip(allgraphs,rows):
        assert i==obj['chart'] and j==obj['projection']
        E=[tuple(p)for p in obj['edges']]
        colour(E,obj['four'],4)
        F=squares(E)
        for x in (0,1):
            old=[f for f in F if x not in sum(f[0],())]
            new=[f for f in F if f not in old]
            assert len(new)==6-2*x
            options=fan(new,x)
            stats=Counter(extend(options,pin)for pin in mark_lists(old))
            assert counts[x]==[stats[True],stats[False]]
            tally[x]+=sum(stats.values())
    print('Independent marked-pattern counts',dict(tally))
def verify_example():
    b=read('witness.json');G=list(map(tuple,b['edges']))
    assert len(G)==25 and len(set().union(*G))==14 and len(squares(G))==11
    colour(G,b['four'],4);colour(G,b['repair'],7);C=colour(G,b['old'],4)
    assert set(C)=={e for e in G if 0 not in e}
    pins={tuple(e):i for i,L in enumerate(b['marks']) for e in L}
    assert all(C[e]==i for e,i in pins.items()) and pins in mark_lists(squares(C))
    assert not extend(fan([f for f in squares(G) if 0 in sum(f[0],())],0),pins)
    assert C[1,6]==C[3,8] and C[3,6]==C[2,8]
    # The two specified equalities alone suffice.
    mini={e:pins[e] for e in ((1,6),(3,8),(3,6),(2,8))}
    assert not extend(fan([f for f in squares(G) if 0 in sum(f[0],())],0),mini)
    core=squares(G)
    while True:
        cnt=Counter(e for a,b in core for e in a+b)
        keep=[(a,b)for a,b in core if all(cnt[e]>=2 for e in a+b)]
        if keep==core:break
        core=keep
    assert core
    print('Nonempty local core of the marked example:',len(core),'faces')
    same=[set(map(tuple,H)) for H in b['same_pairs']]
    assert set.union(*same)==set(pins)
    assert all(any(any({e,f}<=B for B in same)for e,f in F)for F in squares(C))
    states={tuple(k[next(iter(S))]for S in same) for k in mark_lists(squares(C))
            if k.keys()==pins.keys() and all(len({k[e]for e in S})==1 for S in same)}
    def pattern(L):
        names={}
        return tuple(names.setdefault(x,len(names)) for x in L)
    assert {pattern(x)for x in states}=={(0,1,1,0)}|{pattern(d['labels'])for d in b['splits']}
    for d in b['splits']:
        f=colour(G,d['colours'],d['q'])
        assert all(f[e]==i for S,i in zip(same,d['labels'],strict=True)for e in S)
    obj=read('profile.json');H=list(map(tuple,obj['edges']))
    assert obj['edges']==next(x['edges']for x in read('four.json')if x['chart']==5 and x['projection']==0)
    profile=[]
    for key in ['bad','good']:
        d=obj[key];f=colour(H,d['colours'],d['q'])
        assert set(f)=={e for e in H if key=='good' or 0 not in e}
        M={tuple(e):i for S,i in zip(obj['groups'],d['labels'],strict=True)for e in S}
        assert all(f[e]==i for e,i in M.items())
        assert all(any(e in M and r in M and M[e]==M[r] for e,r in F)
                   for F in squares([p for p in H if 0 not in p]))
        assert extend(fan([F for F in squares(H)if 0 in sum(F[0],())],0),M)==(key=='good')
        profile.append((set(M),Counter(M.values())))
    assert profile[0]==profile[1] and profile[0][1]=={0:5,1:4,2:2}
    print('Same marked edges and per-colour counts, opposite extension answers')
def local():
    # Each of six angles is unused, or oriented in either direction.
    pairs=list(combinations(range(4),2))
    total=sends=0;types=Counter()
    for D in product((0,1,2),repeat=6):
        arcs=[(a,b)if d==1 else (b,a) for (a,b),d in zip(pairs,D) if d]
        out=Counter(a for a,b in arcs)
        if 3 in out.values():continue
        l=sum(x==1 for x in out.values());i=sum(x==2 for x in out.values())
        b=sum(out[v]==out[u]==1 for u,v in arcs)
        t=sum(out[v]==1 and out[u]==2 for u,v in arcs)
        r=sum(out[v]==1 and sum(y==v for x,y in arcs)==2 for v in range(4))
        z=sum(out[v]==out[u]==1 and any((v,w)in arcs and (u,w)in arcs for w in range(4)) for v,u in pairs)
        assert 2*i<=(4-l)*(3-l)//2+t and l+2*i+l*(l-1)//2<=6+b
        assert b+t<=l+r and r<=l and t<=2*i and r<=t+z and (i>1 or r<=b)
        cost=l*i+l*(l-1)-b-z
        assert cost+r<=2*l+(2*r if l+2*i>=5 else 0)
        if cost>2*l:
            types[l,i,r]+=1;sends+=1
        for u,v in pairs:
            if min(out[u],out[v])==0:continue
            link=sum((u,w)in arcs and (v,w)in arcs for w in range(4))
            step=int((u,v)in arcs or (v,u)in arcs)
            if out[u]==out[v]==2:assert link+step==2
            if out[u]+out[v]==3:
                if out[v]==2:u,v=v,u
                if (u,v)not in arcs:assert link+step==1
            if out[u]==out[v]==1:assert link+step<=1
        total+=1
    print('Local arrow diagrams',total,'transfer required',sends,dict(types))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    verify_example();local()
    if '--quick' not in sys.argv:verify_marks()
