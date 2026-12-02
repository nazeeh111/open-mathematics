"""Run three disjoint high-index controls with one frozen native CPU worker."""
import argparse
from collections import Counter
from pathlib import Path
import json, shutil, subprocess
from archive73 import basename
from crt73 import ORBITS
from run73 import digest,save
from signs_mod8 import classify
from fold_signs import decide


def run(cpu,output):
    m=json.loads((cpu/'manifest.json').read_text())
    assert m['universe']==ORBITS and m['interval']==[0,ORBITS]
    binary=cpu/'folded73';table=cpu/'crt73.tsv'
    assert m['binary_sha256']==digest(binary) and m['table_sha256']==digest(table)
    output.mkdir(parents=True,exist_ok=True)
    width=m['width']
    starts=[(i//width)*width for i in (13193539758,27007980419,ORBITS-1)]
    for lo in starts:
        hi=min(lo+width,ORBITS);stem=basename(lo,hi);dest=output/(stem+'.txt');receipt=output/(stem+'.json')
        if dest.is_file():
            assert receipt.is_file() and digest(dest)==json.loads(receipt.read_text())['sha256'];continue
        tmp=dest.with_suffix('.partial')
        with tmp.open('w') as f:
            subprocess.run([str(binary),str(table),str(lo),str(hi),'--emit'],stdout=f,check=True)
        counts={};dims={};signs=Counter();seen=set()
        for line in tmp.read_text().splitlines():
            tag,*v=line.split()
            if tag=='range':assert list(map(int,v))==[lo,hi];counts[tag]=hi-lo
            elif tag=='dimension':dims[int(v[0])]=int(v[1])
            elif tag=='solution':
                seed=int(v[0]);s=int(v[1],16);t=int(v[2],16);assert (s,t) not in seen;seen.add((s,t))
                kind,_=classify(146,s,t,12)
                if kind not in ('parity','mod8','exact'):
                    kind,_,rows=decide(73,seed,s,t,walsh=True)
                    if rows:save(output/f'witness-{seed}.json',{'row_masks':rows})
                signs[kind]+=1
            else:assert tag not in counts;counts[tag]=int(v[0])
        assert sum(dims.values())==counts['affine'] and sum(v*(1<<d) for d,v in dims.items())==counts['lifted']
        assert counts['affine']+counts['inconsistent']==hi-lo and len(seen)==2*counts['hits']==2*counts['expanded']
        tmp.replace(dest)
        save(receipt,{'interval':[lo,hi],'counts':counts,'dims':dims,'signs':signs,'sha256':digest(dest)})
        print(stem,counts,'signs',dict(signs),flush=True)
    save(output/'control-provenance.json',{'starts':starts,'width':width,'extent':ORBITS,
         'base_cpu_manifest_sha256':digest(cpu/'manifest.json'),'binary_sha256':digest(binary),
         'table_sha256':digest(table),'coordinator_sha256':digest(Path(__file__))})


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('cpu',type=Path)
    cli.add_argument('output',type=Path)
    a=cli.parse_args()
    if not __debug__:raise RuntimeError('assertions required')
    run(a.cpu.resolve(),a.output.resolve())
