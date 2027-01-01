"""Verify exact six-colour certificates by enumerating lattice incidences independently."""
import argparse
import gzip
from hashlib import sha256
from math import isqrt
from pathlib import Path
from itertools import product
import json

INSTANCES = {
    "root11": (11,12,7,30,168307,2070630),
    "root5": (5,42,3,138,396157,4019634),
}

def verify(name, word):
    L,D,order,directions,vertices,edges = INSTANCES[name]
    if len(word)!=vertices or max(word)>5:
        raise ValueError("wrong word length or colour")
    # In both cases 3L is nonsquare. Enumerate the full integer box
    # bounded by the rational coefficient of the squared length.
    limits = [D, isqrt(D*D//(3*L)), isqrt(D*D//3), isqrt(D*D//L)]
    box = (range(-h,h+1) for h in limits)
    steps = [(a,b,c,d) for a,b,c,d in product(*box)
             if (a*a+3*c*c)+L*(3*b*b+d*d)==D*D and a*b == -c*d]
    def shifted(p,q):
        return (p[0]+q[0],p[1]+q[1],p[2]+q[2],p[3]+q[3])
    pts = {(0,0,0,0)}
    for _ in range(order):
        pts = pts.union(shifted(p,q) for p in pts for q in steps)
    if len(pts)!=vertices or len(steps)!=directions:
        raise ValueError("unexpected graph")
    colors = dict(zip(sorted(pts),word))
    incidences = 0
    for p,col in colors.items():
        for step in steps:
            other = colors.get(shifted(p,step))
            if other==col:
                raise ValueError((p,step,col))
            incidences += other is not None
    if incidences != 2 * edges:
        raise ValueError("edge count")
    return dict(instance=name, vertices=len(pts), edges=incidences//2,
                sha256=sha256(word).hexdigest())

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("word", type=Path)
    parser.add_argument("--instance", choices=INSTANCES, default="root11")
    args=parser.parse_args()
    data=args.word.read_bytes()
    if args.word.suffix==".gz":
        data=gzip.decompress(data)
    print(json.dumps(verify(args.instance,data), sort_keys=True))
