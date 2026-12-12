"""Turn one run's archived parity cases into a standalone Lean module."""
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'lean'))
from generate_half_reflection164_parity import shard_text

def module(row):
    sw,u = row['swap'],row['u']
    data=[]
    for _,s,t,verdict,proof in row['cases']:
        if verdict!='parity':
            continue
        mask=int(proof,16)
        assert mask%2==0 and 0<mask<1<<164
        data.append((int(s,16),int(t,16),[k for k in range(1,164) if mask>>k&1]))
    assert len(data)==row['counts']['parity']
    assert len({(s,t) for s,t,ks in data})==len(data)
    name=f'Split164_{sw}{u}'
    ns=f'HalfReflection164Parity.Split{10*sw+u:02d}'
    source=shard_text('Split',10*sw+u,data,4).replace(ns,name)
    source=source.replace('generate_half_reflection164_parity.py','length164/split_lean.py')
    source+=f'\n#print axioms {name}.excludes\n'
    return name,source

if __name__=='__main__':
    for row in json.loads((HERE/'split.json').read_text()):
        name,source=module(row)
        (HERE.parent/'lean'/f'{name}.lean').write_text(source)
