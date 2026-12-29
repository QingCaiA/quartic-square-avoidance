"""Run from anywhere. No network, no installation, no writes. Python 3.11."""
from pathlib import Path
from collections import Counter
import hashlib,os,json,re,sys,subprocess
root=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError("Do not disable assertions")
os.chdir(root)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def lines(p):return p.read_text(encoding='utf-8-sig').splitlines()
if (root/'SHA256SUMS').exists():
    for line in lines(root/'SHA256SUMS'):
        value,name=line.split('  ',1)
        p=(root/name).resolve()
        assert root in p.parents and sha(p)==value,name
    print("PASS manifest")
a=root/'Lean';log=a/'verification'/'check.txt'
src=json.loads((a/'sources.json').read_bytes())
checked=json.loads((a/'verification'/'modules.json').read_bytes())
for n,v in src['sha256'].items():assert sha(a/n)==v,n
assert set(checked)=={'Quartic.lean'}|{p.relative_to(a).as_posix() for p in (a/'Quartic').glob('*.lean')}
assert len(src['new_modules'])==12 and len(checked)==145
for p,t in checked.items():
    assert t[0]==sha(a/p)
    assert not re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|partial|native_decide|ofReduce\w*|implemented_by|extern|run_tac|run_cmd|proof_wanted|implementedBy|trustCompiler)\b',(a/p).read_text(encoding='utf8'))
L=lines(log)
assert not any(re.search('warning:|error:|PANIC|uncaught exception',w) for w in L)
ax=Counter(tuple(w.split('|')[1:3]) for w in L if w.startswith('AX-ROW|'))
replay=Counter(tuple(w.split('|')[1:3]) for w in L if w.startswith('REPLAY-ROW|'))
assert ax==replay and sum(ax.values())==3527 and max(ax.values())==1
assert sum(m in src['new_modules'] for m,n in ax)==186
names=[w.split()[2] for w in lines(a/'Audit.lean') if w.startswith('#print axioms ')]
assert len(names)==1047 and set(names)<={n for _,n in ax}
for w in L:
    if w.startswith('AX-ROW|'):
        assert set(re.findall(r"[A-Za-z.]+",w.split('|')[4]))<={'propext','Classical.choice','Quot.sound'}
assert 'PASS kernel replay, 145 modules, 3527 declarations, 2654 theorem declarations' in L
print('PASS source hashes, declaration inventory and stored verification logs (not a new Lean run)')
from corridor import reduce_graph
from families import independent,refute,solve
for p in sorted((root/'examples').glob('*.json')):
    if p.name.startswith('bridge-'):continue
    D=json.loads(p.read_bytes()); E=list(map(tuple,D['edges']))
    ans=solve(D['n'],E)
    (independent if ans['avoidable'] else refute)(D['n'],E,ans)
    assert ans['avoidable']==(p.stem!='G9')
D,C,W,B=[json.loads((root/'examples'/('bridge-'+i+'.json')).read_bytes()) for i in ['in','core','proof','out']]
assert json.loads(json.dumps(reduce_graph(**D)))==C and reduce_graph(**D,certificate=W)==B
print('PASS 11 inherited examples and the 60-vertex lift')
def run(*args):
    res=subprocess.run([sys.executable,'-B','-X','utf8',*args],check=True,encoding='utf-8',stdout=subprocess.PIPE)
    print(res.stdout,end='')
    return res.stdout.strip()
run('finite.py')
run('sharp.py')
if '--stress' in sys.argv:
    receipt=(root/'计算回执.txt').read_text(encoding='utf-8-sig')
    for f,size in [('stress5.py','50000'),('test_corridor.py','5000')]:
        trial=run(f,size)
        assert trial in receipt
print('PASS')

