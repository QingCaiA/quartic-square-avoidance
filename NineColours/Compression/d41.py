"""Enumerate actual exterior identifications of the 41 D charts in PAIR13.
No additional exterior edges are needed for existence of a projection.
Run with --record to rebuild the witness file."""
from pathlib import Path
from collections import Counter
import json,gzip,sys
from itertools import combinations,product
from audit import adj,quads,rim,interface,E,peel,readplan,verify_word
root=Path(__file__).resolve().parent/'cases'
def partitions(seq,classes=()):
    if not seq:
        yield {i:g[0] for g in classes for i in g}
        return
    x,*tail=seq
    yield from partitions(tail,classes+((x,),))
    for i,c in enumerate(classes):
        yield from partitions(tail,classes[:i]+(c+(x,),)+classes[i+1:])

def inspect(H,X,T):
    n=adj(H);F=quads(n)
    line,slots=interface(n);Z=tuple(zip(line,X,strict=True))
    P,apart=readplan(n,F,Z,T)
    assert peel(list(map(rim,F))) and not peel(list(map(rim,P)))
    before=sorted(set(X))
    for m in partitions(before):
        if any(m[a]==m[b] for a,b in T):continue
        z={(a,m[u]) for a,u in Z}
        if len(z)!=len(Z):continue
        t={E(m[a],m[b]) for a,b in T}
        G=set(H)|z|t;N=adj(G)
        if max(map(len,N.values()))>4:continue
        if any(len(a&b)>2 for a,b in combinations(N.values(),2)):continue
        def lift(r):
            return frozenset(E(m.get(a,a),m.get(b,b)) for a,b in r)
        actual=quads(N)
        family=[rim(f) for f in actual if set(rim(f))&set(H)]
        if len(P)!=len(family) or {lift(rim(f)) for f in P}!={frozenset(r)for r in family}:continue
        assert not peel(family)
        assert all(m[a]!=m[b] for a,b in apart)
        R=t|{(a,b) for a,b in z if len(n[a])==2}
        yield [m[k] for k in before],sorted(G),len(quads(adj(R)))

def original():
    data=json.loads(gzip.decompress((root/'pairD.gz').read_bytes()))
    for i,(h,rows) in enumerate(data):
        for j,(X,T,word) in enumerate(rows):
            if word is None:yield [i,j],tuple(map(tuple,h)),tuple(X),tuple(map(tuple,T))
def run():
    _,all64=json.loads(gzip.decompress((root/'set64.gz').read_bytes()))
    here={tuple(map(tuple,h)):{(tuple(x),tuple(map(tuple,t))):w for x,t,w in rows} for h,rows in all64}
    records=[];counts=Counter();peaks=Counter();size=Counter(); retained=Counter()
    for pos,H,X,T in original():
        words=here[H][X,T]
        n=adj(H);line,slots=interface(n);Z=tuple(zip(line,X,strict=True))
        P,apart=readplan(n,quads(n),Z,T)
        choices=[tuple(e for e in Z if e[0]==a) for a,b in slots.items()if len(b)==2]
        for M,w in zip(product(*choices),words,strict=True):
            mx,peak=verify_word(list(map(rim,P)),apart,set(M)|set(T),w,Z)
            peaks[peak]+=1
        real=list(inspect(H,X,T))
        assert real and real[0][0]==sorted(set(X))
        maps=[u for u,g,k in real]
        retained.update(k for u,g,k in real)
        counts[len(maps)]+=1
        size[len(choices)]+=1
        records.append(dict(row=pos,inside=H,exits=Z,outer=T,symbols=sorted(set(X)),images=maps,
                            retained_squares=[k for u,g,k in real],words=words))
    assert len(records)==41
    result=dict(charts=len(records),projections=sum(retained.values()),masks=sum(peaks.values()),
        projections_per_chart=counts,two_exit_vertices=size,retained_squares=retained,budget=peaks)
    print(result)
    return dict(summary=result,records=records)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    res=json.dumps(run(),separators=(',',':'))
    path=root/'D41.json'
    if '--record' in sys.argv:path.write_text(res,encoding='utf8')
    assert json.loads(res)==json.loads(path.read_bytes())
