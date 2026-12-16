"""Fresh replay of the published shorter-length exclusions at 106 and 122.
Every fold seed is visited. The cyclic solver skips the larger fold of
each inverse pair and restores the swapped outputs. All output masks are
compared with the earlier public files. Recheck signs with ordinary lags.
"""
if not __debug__:
    raise RuntimeError("verification requires assertions")

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from collections import Counter
import json
import subprocess
from replay import classify, lag, product, star, ones, ROOT, digest

def chunks(p):
    step=1<<22
    for start in range(0,1<<(p//2),step):
        yield p,start,start+step


def read(row, intervals):
    p,start,end=row
    lines=intervals.decode('ascii').splitlines()
    result=[]
    counts={}
    dist={}
    ranges=0
    small=large=0
    for line in lines:
        key,*fields=line.split()
        if key=='solution':
            seed,s,t=[int(x,0) for x in fields]
            j=ones(2*p)
            assert s&1 and t&1 and s^star(s,2*p)==t^star(t,2*p)==j
            assert product(s,t)^product(j,s&t)==1<<(2*p-1)
            d=(s^(s>>p))&ones(p)
            e=(t^(t>>p))&ones(p)
            assert 0<s<=j and 0<t<=j
            assert seed==d&ones(p//2)
            small+=int(d<=e)
            large+=int(d>e)
            assert start<=(min(d,e)&ones(p//2))<end
            result.append((seed,s,t))
        elif key=='range':
            ranges+=1
            assert tuple(map(int,fields))==row
        elif key=='affine_dimension':
            i,n=map(int,fields)
            assert 0<=i<=p//2 and i not in dist and n>0
            dist[i]=n
        else:
            assert len(fields)==1 and key not in counts
            counts[key]=int(fields[0])
    assert set(counts)=={'folds','noninvertible','inconsistent','affine','lifted','rejected',
                         'feasible','unknown','orbit_skipped','expanded'}
    assert ranges==1 and counts['folds']==end-start
    assert (small,large)==(counts['feasible'],counts['expanded'])
    assert len(result)==len(set(result))
    assert {(s,t) for _,s,t in result}=={(t,s) for _,s,t in result}
    assert all(v>=0 for v in counts.values())
    assert counts['unknown']==0
    assert sum(counts[k] for k in ('noninvertible','inconsistent','affine','orbit_skipped'))==end-start
    assert counts['affine']==sum(dist.values())
    assert counts['lifted']==sum(n<<i for i,n in dist.items())
    assert counts['feasible']==counts['lifted']-counts['rejected']
    assert counts['feasible']+counts['expanded']==len(result)
    return counts,result


def run(args):
    d=args.work
    exe=args.binary.resolve()
    src=ROOT/'folded_cyclic.cpp'
    signature=f'{digest(src)} {digest(exe)}\n'
    d.mkdir(parents=True,exist_ok=True)
    path=d/'inputs'
    if path.exists():
        assert path.read_text()==signature
    else:
        assert not any(d.iterdir())
        path.write_text(signature)

    def process(row):
        p,start,_=row
        path=d/f'{2*p}-{start:010}.txt'
        if not path.exists():
            buf=subprocess.check_output([str(exe),*map(str,row),'--emit','--orbits'])
            read(row,buf)
            temp=path.with_suffix('.tmp')
            temp.write_bytes(buf)
            temp.replace(path)
        counts,cases=read(row,path.read_bytes())
        print(row,len(cases),flush=True)
        return counts,cases

    for p in (53,61):
        n=2*p
        rows=[]
        counts=Counter()
        with ThreadPoolExecutor(args.jobs) as pool:
            for results,out in pool.map(process,chunks(p)):
                rows.extend(out)
                counts.update(results)
        rows=sorted(rows)
        assert len(rows)==len(set(rows))
        table=''.join(f'{a}\t{b:#x}\t{c:#x}\n' for a,b,c in rows).encode()
        assert (args.prior/f'{n}-selectors.tsv').read_bytes()==table
        assert counts['folds']==1<<(p//2)
        assert counts['noninvertible']==1
        assert counts['orbit_skipped']==(1<<(p//2-1))-1
        # The uncentered fixed unit fold is z^((p-1)/2), with seed zero.
        signs=Counter()
        verified=[]
        evidence=[]
        for a,b,c in rows:
            status,proof=classify(n,b,c)
            lag.check(n,b,c,status,proof)
            signs[status]+=1
            verified.append(f'{a}\t{b:#x}\t{c:#x}\t{status}\n')
            evidence.append(json.dumps(proof,separators=(',',':'))+'\n')
        assert signature==f'{digest(src)} {digest(exe)}\n'
        (d/f'signs-{n}.tsv').write_text(''.join(verified))
        (d/f'lags-{n}.jsonl').write_text(''.join(evidence))
        report=dict(counts,signs=dict(signs),source=digest(src),binary=digest(exe),
                    table=sha256(table).hexdigest(),length=n)
        (d/f'counts-{n}.json').write_text(json.dumps(report,sort_keys=True,indent=2)+'\n')
        print('complete',report,flush=True)


if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('binary',type=Path)
    ap.add_argument('work',type=Path)
    ap.add_argument('--jobs',type=int,default=1)
    ap.add_argument('--prior',type=Path,default=ROOT/'certificates')
    run(ap.parse_args())
