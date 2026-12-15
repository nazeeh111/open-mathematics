"""Construct the printed orbit representatives, checking their expansion."""
from pathlib import Path
import argparse
import json

root=Path(__file__).resolve().parent
record=json.loads((root/'certificate.json').read_text())
source=json.loads((root.parent/'data/bpz_seed.json').read_text())
def decode(x):
    return tuple(x//7**i%7 for i in range(5))
def word(*x):
    return sum(z%7*7**i for i,z in enumerate(x))
def rotation(x):
    a,b,c,d,e=decode(x)
    return word(2-b,2-c,2-d,2-e,a)
def orbit(x):
    values=set()
    y=x
    for _ in range(5):
        values.add(y)
        y=rotation(y)
    if y!=x:raise ValueError('order')
    return values
def inv(x):
    a,b,c,d,e=decode(x)
    return word(a,d,2-b,2-e,c)
r=[a for a,b in record['pairs']]
C=set(source['X'])-set(r)
representatives=sorted({min(orbit(x)) for x in C})
if set().union(*(orbit(x) for x in representatives))!=C or len(C)!=357:
    raise ValueError('incorrect expansion')
B=set(source['I0'])-{a for a,b in source['private_pairs']}
if {inv(x) for x in C}|{8888,15384}!=B:
    raise ValueError('first representative')
def lines(data,w=10):
    return ('\\\\\n').join(' & '.join(str(n) for n in data[i:i+w]) for i in range(0,len(data),w))
def row(name,data):
    return "\\newcommand{\\"+name+"}{"+",".join(map(str,data))+"}"
out=['% Checked orbit representatives. Coordinates are little-endian.',
     r'\newcommand{\CoreRows}{'+lines(representatives)+'}',
     r'\newcommand{\CoreReps}{'+str(len(representatives))+'}',
     row('Hseed',source['PH']),row('Vseed',source['PV']),
     row('OuterPoints',r),
     r'\newcommand{\EndRows}{'+lines([b for a,b in record['pairs']])+'}',
     r'\newcommand{\LeafRows}{'+lines(r)+'}',
     r'\newcommand{\Removed}{'+lines(record['second_drop'],8)+'}',
     r'\newcommand{\Added}{'+lines(record['second_add'],8)+'}']
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--write',action='store_true',help='regenerate the manuscript macros')
args=parser.parse_args()
tex=(root.parent.parent if root.parent.name=='anc' else root)/'core.tex'
wanted=('\n'.join(out)+'\n').encode()
if args.write:
    tex.write_bytes(wanted)
elif tex.read_bytes()!=wanted:
    raise ValueError('printed tables differ from their checked expansions')
print(len(representatives),'orbits,',len(C),'points')
