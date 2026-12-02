"""Regenerate the degree-through-27 prefix transcript for six terms at 17."""
from argparse import ArgumentParser
import gzip
from pathlib import Path
import subprocess
from six_tap_boundaries import raw_candidates, shapes
from quaternary_lifts import scan

HERE=Path(__file__).resolve().parent


def row_order(shape,w):
    left={}
    right={}
    index=0
    for j,k in enumerate(shape):
        if k!='R':
            left[j]=w[index]
            index+=1
    for j in reversed(range(len(shape))):
        if shape[j] in 'PR':
            right[j]=w[index]
            index+=1
    assert index==len(w)
    return tuple((left.get(j,0),left[j] if k=='M' else right.get(j,0))
                 for j,k in enumerate(shape))


def generate(path):
    allowed=set(scan(17,6)['surviving_coefficients'])
    with path.open('w') as out:
        for s in shapes():
            rows=set(raw_candidates(s,allowed,17,4))
            for w in sorted(rows,key=lambda v:row_order(s,v)):
                print(s,*w,file=out)


if __name__=='__main__':
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('work',type=Path)
    cli.add_argument('--cxx',default='c++')
    cli.add_argument('--archive',type=Path,default=HERE/'certificates/six-degree17-capped.log.gz')
    a=cli.parse_args()
    a.work.mkdir(exist_ok=True,parents=True)
    data=a.work/'coefficients.tsv'
    binary=a.work/'six-tap-degree17'
    transcript=a.work/'prefixes.txt'
    generate(data)
    subprocess.run([a.cxx,'-std=c++17','-O3',str(HERE/'six_tap_degree17.cpp'),'-o',str(binary)],check=True)
    with transcript.open('w') as out:
        subprocess.run([str(binary.resolve()),str(data)],check=True,stdout=out)
    with gzip.open(a.archive,'rb') as archive:
        if transcript.read_bytes()!=archive.read():raise ValueError('prefix transcript mismatch')
    print('Complete prefix transcript reproduced; the capped rows require the separate cluster replay.')
