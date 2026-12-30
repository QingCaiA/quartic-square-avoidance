"""Finite old-marking quantifiers on the 52 minimal projections.
One record = one choice of opposite edges on each old square plus
one exact partition into old colours, up to renaming. No colour search
is used for failure: the forced equalities conflict even with new names."""
from d41 import original,inspect,root,adj,quads,rim,json,sys,Counter
def join(gs,a,b):
    L={a,b};t=[]
    for r in gs:
        if a in r or b in r:L.update(r)
        else:t.append(r)
    return t+[L] if len(set().union(*L))==2*len(L) else None
def orientations(F,i=0,gs=()):
    if i==len(F):
        yield gs
        return
    a,b,c,d=F[i]
    for x,y in [(a,c),(b,d)]:
        ng=join(gs,x,y)
        if ng is not None:yield from orientations(F,i+1,ng)
def patterns(gs,prefix=()):
    if not gs:
        yield prefix
        return
    u,*tail=gs
    yield from patterns(tail,prefix+(u,))
    for i,v in enumerate(prefix):
        if len(set().union(*(v|u)))==2*len(v|u):
            yield from patterns(tail,prefix[:i]+(v|u,)+prefix[i+1:])
def feasible(F,gs,marked,h=0):
    if h==len(F):
        # All old colours and, at worst, one new name per untouched class.
        assert len(gs)<=9
        return True
    a,b,c,d=F[h]
    for u,v in [(a,c),(b,d)]:
        ng=join(gs,u,v)
        if ng and sum(not z.isdisjoint(ng[-1]) for z in marked)<=1 and feasible(F,ng,marked,h+1):return True
    return False
def count(G,x):
    A=quads(adj(G));F=[rim(f) for f in A if x not in f];N=[rim(f) for f in A if x in f]
    ok=bad=0
    for gs in orientations(F):
        for p in patterns(gs):
            assert len(p)<=9
            if feasible(N,p,p):ok+=1
            else:bad+=1
    return [ok,bad]
def run():
    stats=Counter();rows=[]
    for i,(pos,H,X,T) in enumerate(original()):
        for j,(images,G,z) in enumerate(inspect(H,X,T)):
            v=[count(G,x) for x in (0,1)]
            for x,(a,b) in enumerate(v):
                assert a
                stats['ok'+str(x)]+=a;stats['bad'+str(x)]+=b
                stats['has_bad'+str(x)]+=int(bool(b))
            rows.append([i,j,*v])
    print(stats)
    return dict(counts=stats,rows=rows)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    result=run()
    f=root/'markers.json'
    if '--record' in sys.argv:f.write_text(json.dumps(result,indent=1),encoding='utf8')
    assert json.loads(f.read_bytes())==result
