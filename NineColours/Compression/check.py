"""Quick self-contained checks or a complete independent finite audit."""
from pathlib import Path
from collections import Counter
import hashlib,json,subprocess,sys,re
root=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(f):return json.loads((root/f).read_bytes())
def integrity():
    manifest=root/'SHA256SUMS'
    count=0
    for row in manifest.read_text(encoding='utf8').splitlines():
        h,f=row.split('  ',1)
        p=(root/f).resolve()
        assert root in p.parents and p.is_file() and sha(p)==h,f
        count+=1
    for p in root.glob('*.md'):
        for t in re.findall(r'\]\(([^)]+)\)',p.read_text(encoding='utf8')):
            if not t.startswith('http'):
                assert (root/t.split('#')[0]).is_file(),(p,t)
    print('Checked',count,'hashes and local report links',flush=True)
def lean():
    r=read('receipt.json');lock=read('lock.json');mods=read('modules.json')
    assert all(r[k]==lock[k]for k in ('external','version','tool'))
    assert len(r['external'])==1934
    assert list(r['modules'])==mods+['Replay'] and len(mods)==25
    for m,v in r['modules'].items():
        path=m.replace('.','/')+'.lean'
        f=next(p for p in (root/'Lean'/path,root/'support'/path)if p.is_file())
        assert sha(f)==lock['sources'][m]==v['src']
    assert r['verify']==sha(root/'verify.py')
    assert len(r['roots'])==16 and any(k=='Quartic.Core.main9' for k,_ in r['roots'])
    assert 'does not depend on any axioms' in r['modules'][mods[-1]]['stdout']
    log=r['modules']['Replay']['log']
    assert 'PASS kernel replay: 25 modules, 500 declarations, 270 theorems' in log
    assert 'PHYSICAL 500 unique 500 duplicates 0' in log
    assert len([s for s in log if s.startswith('AXIOMS 500 declarations, 4327 visited')])==2
    print('Verified recorded Lean replay and its source hashes (no rebuild)',flush=True)
def totals():
    check=read('cases/checks.json')
    def allof(k):return sum((Counter(v[k])for v in check.values()),Counter())
    assert allof('counts')==dict(roots=47,inside=6338,records=351537,marks=1518134)
    assert allof('charges')=={'6':1293887,'7':174170,'8':50077}
    assert allof('layer')==dict(open=269847,skeleton=229,inside=67821,last=13640)
    assert max(map(int,check['66']['charges']))==7
    assert read('cases/D41.json')['summary']['budget']=={'6':152}
    print('Table totals',dict(allof('counts')),flush=True)
def run(*args):
    subprocess.run([sys.executable,'-B','-X','utf8',*args],cwd=root,check=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    integrity();lean();totals()
    for p in ['d41.py','markers.py','second.py','legacy.py','samples.py','compress.py']:run(p)
    if '--quick' not in sys.argv:run('audit.py')
    print('PASS', 'quick' if '--quick' in sys.argv else 'complete finite verification')
