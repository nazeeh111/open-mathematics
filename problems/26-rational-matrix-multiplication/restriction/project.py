"""Exact restrictions of trace(ABC) from (4,4,p) to (4,4,4)."""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path


def basis(rows):
    pivots = {}
    for row in rows:
        v = list(map(Q,row))
        for i,b in sorted(pivots.items()):
            if v[i]:
                t = v[i]
                v = [a-t*c for a,c in zip(v,b)]
        pivot = next((i for i,a in enumerate(v) if a),None)
        if pivot is None:
            continue
        v = [a/v[pivot] for a in v]
        for i,b in pivots.items():
            if b[pivot]:
                pivots[i] = [a-b[pivot]*c for a,c in zip(b,v)]
        pivots[pivot] = v
    return tuple(tuple(row) for _,row in sorted(pivots.items()))


def eye(n):
    return tuple(tuple(int(i==j) for i in range(n)) for j in range(n))


def perp(space,p):
    pivots = [next(i for i,x in enumerate(v) if x) for v in space]
    return [tuple(-space[pivots.index(i)][j] if i in pivots else int(i==j)
                  for i in range(p)) for j in range(p) if j not in pivots]


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def compatible(e,f,d):
    required = len(e)+len(f)-d
    return required <= 0 or len(basis([[dot(x,y) for y in f] for x in e])) >= required


def extend(e,f,d,p):
    for x in eye(p):
        if len(e)==d:
            break
        enlarged = basis((*e,x))
        if len(enlarged)>len(e) and compatible(enlarged,f,d):
            e = enlarged
    assert len(e)==d
    return e


def kill_spaces(factors,d):
    support = {}
    for r,rows in enumerate(factors):
        space = basis(rows)
        assert space
        if len(space)<=d:
            support[space] = support.get(space,0) | (1<<r)
    spaces = {()}
    for space in support:
        extended = set()
        for other in spaces:
            if len(other)<d:
                joined = basis((*other,*space))
                if len(joined)<=d:
                    extended.add(joined)
        spaces.update(extended)
    result = {}
    for e in spaces:
        mask = support.get(e,0)
        for s,bits in support.items():
            if len(s)<len(e) and basis((*e,*s))==e:
                mask |= bits
        result[e] = mask
    return result


def matrices(terms,p):
    v = [[b[i*p:(i+1)*p] for i in range(4)] for _,b,_ in terms]
    wt = [[c[j::4] for j in range(4)] for _,_,c in terms]
    return v,wt


def optimize(terms,p):
    d = p-4
    v,wt = matrices(terms,p)
    left,right = [kill_spaces(forms,d) for forms in (v,wt)]
    best = -1
    candidates = []
    for e,a in left.items():
        for f,b in right.items():
            count = (a|b).bit_count()
            if count<best or not compatible(e,f,d):
                continue
            if count>best:
                candidates = []
                best = count
            candidates.append((e,f))
    witnesses = set()
    for e,f in candidates:
        e = extend(e,f,d,p)
        f = extend(f,e,d,p)
        witnesses.add((e,f))
    return best,sorted(witnesses),len(left),len(right)


def restrict(terms,p,e,f):
    l = perp(e,p)
    rt = perp(f,p)
    lr = [[dot(x,y) for y in rt] for x in l]
    augmented = basis([r+list(v) for r,v in zip(lr,eye(4))])
    assert [r[:4] for r in augmented] == list(eye(4))
    inv = [r[4:] for r in augmented]
    # R = R0 (L R0)^(-1); store transposed for dot products.
    rt = [[dot(col,vec) for vec in zip(*rt)] for col in zip(*inv)]
    assert [[dot(x,y) for y in rt] for x in l]==[list(x) for x in eye(4)]
    out = []
    v,wt = matrices(terms,p)
    for (a,_,_),b,c in zip(terms,v,wt):
        bb = [dot(row,col) for row in b for col in l]
        # Transpose the trace factor to the standard row-major output.
        cc = [dot(row,col) for row in c for col in rt]
        if any(bb) and any(cc):
            out.append((a,bb,cc))
    return out


def load(path):
    return [[[Q(x) for x in v] for v in t] for t in json.loads(path.read_text())]


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('seed',type=Path)
    parser.add_argument('--output',type=Path)
    args = parser.parse_args()
    ts = load(args.seed)
    p = len(ts[0][1])//4
    assert p in (5,6) and all([len(v) for v in t]==[16,4*p,4*p] for t in ts)
    best,witnesses,n,m = optimize(ts,p)
    out = restrict(ts,p,*witnesses[0])
    assert len(out) == len(ts)-best
    print(f'{len(ts)} slots, {n} and {m} kernel spans. Maximum removals {best}; {len(out)} products survive.')
    print('Kernel rows:',[[[str(x) for x in row] for row in s] for s in witnesses[0]])
    if args.output:
        args.output.write_text(json.dumps(out,default=str)+'\n')
