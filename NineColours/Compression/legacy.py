"""Map every null record of PAIR13 to the rebuilt tables. Check the
archived slices offline or compare them to a supplied prior cases directory."""
from pathlib import Path
from collections import Counter
import json,gzip,sys,hashlib
from restore import locate,project,index,root
from audit import adj,interface,readplan,rim,peel,quads

def gather(old):
    data={}
    for name in 'DABCYXT':
        raw=(old/('pair'+name+'.gz')).read_bytes()
        rows=json.loads(gzip.decompress(raw))
        sliced=[]
        for h,records in rows:
            keep=[[x,t] for x,t,w in records if w is None]
            if keep:sliced.append([h,keep])
        data[name]=[hashlib.sha256(raw).hexdigest(),sliced]
    return json.dumps(data,separators=(',',':')).encode()

def crosscheck(data):
    grouped=Counter();seen=set();masks=0
    for name,(digest,rows) in data.items():
        assert len(digest)==64
        grouped[name]=0
        for h,seq in rows:
            H=tuple(map(tuple,h));N=adj(H)
            line,_=interface(N)
            p,q,I,f=locate(H,0,1)
            F=quads(N)
            assert peel(list(map(rim,F)))
            for x,t in seq:
                Z=tuple(zip(line,x,strict=True));T=tuple(map(tuple,t))
                Q,_=readplan(N,F,Z,T)
                assert not peel(list(map(rim,Q)))
                X,R,_=project(adj(H+Z+T),I,f)
                words=index(p,q,I)[X,R]
                assert len(words)==2**sum(len(n)==2 for n in N.values())
                seen.add((p,q,I,X,R))
                grouped[name]+=1;masks+=len(words)
    counts=json.loads((root/'checks.json').read_bytes())
    assert len(seen)==sum(t['layer']['last']for t in counts.values())
    assert sum(grouped.values())==13652 and grouped['D']==41
    return dict(old=grouped,total=sum(grouped.values()),distinct_images=len(seen),marks=masks)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    src=root/'legacy.gz'
    if '--source' in sys.argv:
        payload=gather(Path(sys.argv[sys.argv.index('--source')+1]))
        if '--record' in sys.argv:src.write_bytes(gzip.compress(payload,mtime=0))
        assert gzip.decompress(src.read_bytes())==payload
    result=crosscheck(json.loads(gzip.decompress(src.read_bytes())))
    print(result)
    dest=root/'legacy.json'
    if '--record' in sys.argv:dest.write_text(json.dumps(result,indent=1),encoding='utf8')
    assert result==json.loads(dest.read_bytes())
