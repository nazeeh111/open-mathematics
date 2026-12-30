"""Match all Lean reports and source dependencies. Run from this directory."""
from pathlib import Path
import hashlib,re,sys
if not __debug__: raise SystemExit('Enable assertions')
root=Path(__file__).resolve().parent
stage=root / (sys.argv[1] if len(sys.argv)>1 else 'build')
consumer=root / (sys.argv[2] if len(sys.argv)>2 else 'build/ImportAngles.log')
allowed={'propext','Classical.choice','Quot.sound'}
files={p.stem:p for p in (root/'src').glob('*.lean')}
assert len(files)==25, len(files)
seen=set()
def check_source(src,log):
    code=src.read_text()
    assert not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe)\b',code),src
    text=log.read_text()
    assert not re.search(r'\b(?:warning|error):|sorryAx',text),log
    claims=re.findall(r'^#print axioms (\S+)$',code,re.M)
    reports=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]",text)
    assert len(claims)==len(reports)>0,(src,len(claims),len(reports))
    for expected,(actual,listed) in zip(claims,reports):
        assert actual==expected or actual.endswith('.'+expected),(src,expected,actual)
        assert set(re.split(r',\s*',listed))<=allowed,(actual,listed)
        seen.add(actual)
    print(hashlib.sha256(src.read_bytes()).hexdigest(),src.name,len(claims))
    return len(claims)
total=0
for mod,src in sorted(files.items()):
    obj=stage/(mod+'.olean')
    assert obj.is_file() and obj.stat().st_size>0 and obj.stat().st_mtime_ns>=src.stat().st_mtime_ns,mod
    total+=check_source(src,stage/(mod+'.log'))
assert total==len(seen)
print(len(files),'compiled modules and',total,'distinct declaration reports.')
roots=[root/'ImportAngles.lean']
reachable=set()
while roots:
    p=roots.pop()
    for mod in re.findall(r'^import (\S+)$',p.read_text(),re.M):
        if mod in files and mod not in reachable:
            roots.append(files[mod])
            reachable.add(mod)
assert reachable==set(files)
others=check_source(root/'ImportAngles.lean',consumer)
assert others==8
print('Independent consumer loads every source and passes',others,'reports.')
print('Total',total+others,'checks covering',len(seen),'distinct declarations.')
print('Only standard Lean axioms appeared.')
