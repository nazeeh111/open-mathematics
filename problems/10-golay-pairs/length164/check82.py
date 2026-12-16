"""Reconcile the ordinary and cyclic fold enumerations at half length 41."""

if not __debug__:
    raise RuntimeError('verification requires Python assertions, run without -O')

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from scan_audit import check_signs,product,star
from fold_signs import character_solve, sign_equations

ROOT=Path(__file__).resolve().parent.parent


def build(work,compiler):
    source=(ROOT/'fold_search.cpp').read_text()
    token='array<int, 5> kSupportedHalfLengths{5, 13, 29, 53, 61}'
    assert source.count(token)==1
    ref=work/'rows82.cpp'
    ref.write_text(source.replace(token,'array<int, 6> kSupportedHalfLengths{5, 13, 29, 41, 53, 61}'))
    for src,name,log in ((ref,'direct','fold.jsonl'),(ROOT/'folded_cyclic.cpp','cyclic','cyclic.log')):
        binary=(work/name).resolve()
        subprocess.run([compiler,'-std=c++17','-O3',str(src),'-o',str(binary)],check=True)
        with (work/log).open('w') as out:
            subprocess.run([str(binary),'41','0','1048576','--emit'],check=True,stdout=out)


def audit(work):
    events=[json.loads(line) for line in (work/'fold.jsonl').read_text().splitlines()]
    run=events.pop()
    assert run['type']=='summary' and (run['p'],run['start'],run['end'])==(41,0,1<<20)
    assert all(row['type']=='survivor' and row['p']==41 for row in events)
    first=sorted((int(e['seed']),int(e['S']),int(e['T'])) for e in events)
    other=[]
    report={}
    dimensions={}
    ranges=0
    for line in (work/'cyclic.log').read_text().splitlines():
        label,*values=line.split()
        if label=='solution':
            seed,s,t=values
            other.append((int(seed),int(s,16),int(t,16)))
        elif label=='range':
            ranges+=1
            assert values==['41','0','1048576']
        elif label=='affine_dimension':
            k,size=map(int,values)
            assert 0<=k<=20 and size>0 and k not in dimensions
            dimensions[k]=size
        else:
            assert label not in report and len(values)==1
            report[label]=int(values[0])
    assert ranges==1
    assert set(report)=={'folds','noninvertible','inconsistent','affine',
                         'lifted','rejected','feasible','unknown'}
    assert all(x>=0 for x in report.values())
    assert run['folds']==report['folds'] and run['nonexact']==report['rejected']
    assert sum(dimensions.values())==report['affine']
    assert sum(size<<k for k,size in dimensions.items())==report['lifted']
    # The ordinary program also counts inconsistent systems by nullity.
    all_dims=run['kernel_dimensions']
    assert all(k==str(int(k)) and 0<=int(k)<=20 and v>=0 for k,v in all_dims.items())
    assert sum(all_dims.values())==run['folds']-run['nonunit']
    assert all(all_dims.get(str(k),0)>=v for k,v in dimensions.items())
    assert first==sorted(other) and len(set(first))==len(first)
    assert report['folds']==1<<20 and report['unknown']==0
    assert report['noninvertible']+report['inconsistent']+report['affine']==1<<20
    assert report['feasible']==len(first)==report['lifted']-report['rejected']
    for a,b in [('noninvertible','nonunit'),('inconsistent','rejected'),
                ('affine','feasible_folds'),('lifted','candidates'),('feasible','exact_survivors')]:
        assert report[a]==run[b]
    rows=[]; counts=Counter()
    for seed,s,t in first:
        j=(1<<82)-1
        assert s&1 and t&1 and s^star(s,82)==t^star(t,82)==j
        assert ((s^(s>>41))&((1<<20)-1))==seed
        assert product(s,t)^product(j,s&t)==1<<81
        status=check_signs(82,s,t)
        assert character_solve(sign_equations(82,s&~t,s&t)) is None
        rows.append(f'{seed}\t{s:#x}\t{t:#x}\t{status}\n')
        counts[status]+=1
    assert {(s,t) for _,s,t in first}=={(t,s) for _,s,t in first}
    raw=''.join(rows).encode()
    report.update(signs=dict(counts),sha256=sha256(raw).hexdigest())
    return raw,report


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('folder',type=Path)
    p.add_argument('--compiler',default='c++')
    p.add_argument('--reuse',action='store_true')
    a=p.parse_args()
    a.folder.mkdir(parents=True,exist_ok=True)
    if not a.reuse:build(a.folder,a.compiler)
    table,result=audit(a.folder)
    (a.folder/'signs82.tsv').write_bytes(table)
    print(json.dumps(result,indent=2,sort_keys=True))
