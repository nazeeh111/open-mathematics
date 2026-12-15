"""Form a new side book, split its products by origin, and place it.

The cut is a proposal. The certificate checkers read the resulting products,
verify every separation including cross-book comparisons, and count them.
"""
import argparse
from fractions import Fraction
from hashlib import sha256
from math import prod
from pathlib import Path
import json
import subprocess

from conditioning import current, optimize, order_of
from finalize import export, load_file, source
from refine import read, side, expand
from replay import compress
from verify import (bits, check, factor, indices, ordinary_mask, overlap_index, root_floor)


def split_by_origin(doc, key, donor):
    """Each emitted product lies in X^k or in one specified old product."""
    old = doc['books'][key]
    fs = [factor(f) for f in doc['factors']]
    masks = [bits(f) for f in fs]
    index = overlap_index(fs,old)
    plain = ordinary_mask()
    def classify(r):
        u = [bits(f) for f in r]
        if all(t&plain == t for t in u):
            return [r]
        meet = -1
        for f,by_point in zip(r,index,strict=True):
            candidates = 0
            for point in f:
                candidates |= by_point.get(point,0)
            meet &= candidates
        for j in indices(meet):
            if all(t&masks[h] == t for t,h in zip(u,old[j],strict=True)):
                return [r]
        # Put the entire ordinary intersection in one product. In each
        # intersection with an old row, remove the ordinary words by the
        # first axis missing X. The old rows are mutually disjoint.
        parts=[]
        x=[m&plain for m in u]
        if all(x):
            parts.append(tuple(tuple(indices(m)) for m in x))
        for j in indices(meet):
            block=[m&masks[h] for m,h in zip(u,old[j],strict=True)]
            for a,m in enumerate(block):
                rest=m&~plain
                if rest:
                    sub=block[:a]+[rest]+block[a+1:]
                    parts.append(tuple(tuple(indices(b)) for b in sub))
                block[a]&=plain
                if not block[a]:
                    break
        check(sum(prod(map(len,w)) for w in parts)==prod(map(len,r)), 'origin split')
        return parts
    rows=[s for r in source(donor,key) for s in classify(r)]
    tag=key+',alt'
    check(tag not in doc['books'],'already present')
    lookup={f:i for i,f in enumerate(fs)}
    def id_of(f):
        if f not in lookup:
            lookup[f]=len(doc['factors'])
            doc['factors'].append(list(f))
        return lookup[f]
    doc['books'][tag]=[[id_of(f) for f in r] for r in rows]
    doc['links'].append([key,tag])
    return rows


def obtain(doc,k,engine,folder,profile,*,initial=False):
    key=str(k)
    x=tuple(indices(ordinary_mask()))
    a=source(doc,key)
    b=[(x,)*k]
    j,q=profile
    price=round(Fraction((367**k-277**k)//2-q,j-367**k)*10**6)
    depth={5:4,6:2}.get(k,2)
    cap,flow=40000,60000
    if k==5 and not initial:
        # The exact, measured ratio at the first 39-version witness.
        # preceding.initial verifies its six-place rounding independently.
        price,depth,cap,flow=15575061,6,60000,95000
    digest=sha256(engine.read_bytes())
    for f in (Path(__file__),Path(__file__).with_name('finalize.py'),Path(__file__).resolve().parents[1]/'verify.py'):
        digest.update(f.read_bytes())
    digest.update(json.dumps([price,depth,cap,flow,a,b],separators=(',',':')).encode())
    work=folder/digest.hexdigest()
    work.mkdir(exist_ok=True,parents=True)
    dest=work/'alternative.json.gz'
    if not dest.is_file():
        export(work/'sides',a,b)
        with (work/'sides').open() as inp,(work/'cut.log').open('w') as log:
            cmd=[str(engine)]+(['--skip-fill'] if k>=6 else [])
            cmd += [str(work/'step'),str(depth),str(price),str(cap),str(flow),'1000000']
            subprocess.run(cmd,stdin=inp,stdout=log,stderr=log,check=True)
        raw=max(work.glob('step.*.cut'),key=lambda p:int(p.name.split('.')[1]))
        data=load_file(raw,key)
        compress(dest,data)
    return read(dest)


def add(doc,sides,k,donor,slots,depth=-1):
    key=str(k)
    tag=key+',alt'
    rows=split_by_origin(doc,key,donor)
    sides[tag]=side(rows)
    check(sides[tag]==side(source(donor,key)), 'changed profile')
    g=current(sides,doc,doc['copies'])
    check(g.mass==int(doc['M']), 'starting count')
    order=order_of(g)
    print('width',k,len(rows),'products',sides[tag],flush=True)
    chosen=[]
    changed=set()
    for slot in slots:
        values,mass=optimize(g,order,slot,depth,width=k)
        if mass>g.mass:
            print('column',slot,'new rate alone',root_floor(mass),flush=True)
            changed.add(slot)
            chosen.extend(values)
    copies=[z for z in doc['copies'] if z[1] not in changed]+chosen
    final=current(sides,doc,copies)
    check(final.mass>g.mass and tag in final.used, 'no verified gain')
    doc.update(M=str(final.mass),lower=root_floor(final.mass),copies=copies)
    print('after',k,doc['lower'],'copies',len(copies),'slots',sum(len(t[3]) for t in copies),flush=True)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('input',type=Path)
    p.add_argument('engine',type=Path)
    p.add_argument('cache',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('widths',nargs='+',type=int)
    p.add_argument('--profile',type=Path)
    p.add_argument('--initial',action='store_true',help='use the earlier price at width five')
    args=p.parse_args()
    doc=read(args.input)
    if args.profile:
        sides=read(args.profile)['side_counts']
    else:
        sides={'2':(134753,27512),**{k:side(v) for k,v in expand(doc).items()}}
    # Keep metadata after the books and instructions, as in the archived payload.
    for k in ('links','copies','M','lower'):
        doc[k]=doc.pop(k)
    for k in args.widths:
        donor=obtain(doc,k,args.engine.resolve(),args.cache,sides[str(k)],initial=args.initial)
        add(doc,sides,k,donor,range(10))
        compress(args.output,doc)


if __name__=='__main__':
    main()
