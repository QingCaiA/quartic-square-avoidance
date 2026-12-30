"""Read back every named axiom report without rebuilding Lean."""
from pathlib import Path
import re,json
d=Path(__file__).resolve().parent
r=json.loads((d/'receipt.json').read_bytes())
keys=re.findall(r'^#print axioms (\S+)',(d/'Lean/Quartic/ObstructionNine.lean').read_text('utf8'),re.M)
log=r['modules']['Quartic.ObstructionNine']['stdout']
assert len(set(keys))==len(keys)==17
for name in keys:
    lines=[s for s in log.splitlines() if s.startswith("'"+name+"' ")]
    assert len(lines)==1
    if name=='Quartic.Core.cornerTrap':
        assert lines[0]=="'"+name+"' does not depend on any axioms"
    else:
        req=dict(r['roots'])[name]
        assert set(req.split(', '))<={'propext','Classical.choice','Quot.sound'}
        assert lines[0]=="'"+name+"' depends on axioms: ["+req+"]"
print('PASS 17 named outputs, including the axiom-free cornerTrap')
