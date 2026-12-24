"""Compare exact witnesses against reproducible floating-point baselines."""
import csv
import json
import argparse
from pathlib import Path
import numpy as np
from search import design
from certify import verify
from check_cyclic import verify as verify_cyclic

HERE=Path(__file__).resolve().parents[1]


def baseline(m,kind,seed,folder):
    return design(m,kind,seed,0,0,folder/f'm{m}-{kind}-{seed}.json')[-1]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--dir',default=Path('.runs/base'),type=Path)
    p.add_argument('--count',default=32,type=int)
    p.add_argument('--dimensions',nargs='+',default=list(range(2,11)),type=int)
    args=p.parse_args()
    table=[]
    for m in args.dimensions:
        def score(name,seed=0):
            return baseline(m,name,seed,args.dir)
        random=np.array([score('gaussian',seed) for seed in range(args.count)])
        r=json.loads((HERE/f'certificates/cyclic/cyclic-{m}.json').read_text())
        verify_cyclic(r)
        best=[r['lo']/r['den'],r['hi']/r['den']]
        name=f'm{m}-refined' if m in (5,8) else f'm{m}'
        path=HERE/f'certificates/frames/{name}.json'
        if path.exists():
            w=json.loads(path.read_text())
            verify(w)
            best=[w['lo']/w['den'],w['hi']/w['den']]
        specials=[score(kind) if m in (3,7,9) else None for kind in ('paley','seidel')]
        nums=[np.min(random),np.median(random),np.max(random),score('vandermonde'),
              score('harmonic'),*specials,score('ico') if m==3 else None,
              r['lo']/r['den'],r['hi']/r['den'],*best]
        row=[m,args.count]+[format(x,'.12g') if x is not None else '' for x in nums]
        table.append(row)
        print(row,flush=True)
    with (args.dir/'benchmark.csv').open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow('m count spherical_min spherical_median spherical_max vandermonde harmonic residue_equal_weight paley_seidel ico cyclic_lo cyclic_hi design_lo design_hi'.split())
        w.writerows(table)


if __name__=='__main__':
    main()
