"""Classify proportional factors after a one-dimensional rational quotient."""
from collections import defaultdict
from itertools import combinations,product
from math import isqrt
from project import Q,basis,perp,matrices,load,dot,restrict
from pathlib import Path


def direction(v):
    pivot = next((x for x in v if x),0)
    return tuple(Q(x,pivot) for x in v) if pivot else ()


def roots(a,b,c):
    if not a:
        return [] if not b else [-c/b]
    disc = b*b-4*a*c
    if disc<0:
        return []
    top,bot = isqrt(disc.numerator),isqrt(disc.denominator)
    if top*top != disc.numerator or bot*bot != disc.denominator:
        return []
    d = Q(top,bot)
    return {(-b+d)/(2*a),(-b-d)/(2*a)}


def catalogue(forms):
    p = len(forms[0][0])
    points,lines = set(),set()
    rowspaces = [basis(m) for m in forms]
    for s in rowspaces:
        if len(s)==1:
            points.add(s[0])
    for r,s in combinations(range(len(forms)),2):
        x,y = forms[r],forms[s]
        if direction(sum(x,[]))==direction(sum(y,[])):
            continue
        polynomial = None
        for (i,j),(h,k) in product(combinations(range(4),2),combinations(range(p),2)):
            a = y[i][h]*y[j][k]-y[j][h]*y[i][k]
            b = x[i][h]*y[j][k]+y[i][h]*x[j][k]-x[j][h]*y[i][k]-y[j][h]*x[i][k]
            c = x[i][h]*x[j][k]-x[j][h]*x[i][k]
            if a or b or c:
                polynomial = a,b,c
                break
        if polynomial:
            for t in roots(*polynomial):
                z = basis([[a+t*b for a,b in zip(u,v)] for u,v in zip(x,y)])
                if len(z)==1:
                    points.add(z[0])
        else:
            joined = basis(rowspaces[r]+rowspaces[s])
            assert len(joined) in (1,2)
            if len(joined)==2:
                lines.add(joined)
    for l,m in combinations(lines,2):
        if len(basis(l+m))==3:
            (point,) = perp(basis(perp(l,p)+perp(m,p)),p)
            points.add(direction(point))
    samples = {x:(x,) for x in points}
    for a,b in lines:
        t = 0
        while (v:=direction([x+t*y for x,y in zip(a,b)])) in points:
            t += 1
        samples[v] = (a,b)
    t = 0
    while True:
        v = direction([t**i for i in range(p)])
        if v not in points and all(len(basis(l+(v,)))==3 for l in lines):
            samples[v] = tuple(tuple(int(i==j) for i in range(p)) for j in range(p))
            break
        t += 1
    patterns = {}
    for h in sorted(samples):
        i = next(j for j,a in enumerate(h) if a)
        labels = [direction([x-row[i]*v for row in m for x,v in zip(row,h)]) for m in forms]
        classes = {}
        key = tuple(classes.setdefault(x,len(classes)+1) if x else 0 for x in labels)
        patterns.setdefault(key,[]).append((h,samples[h]))
    return patterns,(len(points),len(lines),len(samples))


def groups(pair):
    result = defaultdict(list)
    for r,(i,j) in enumerate(zip(*pair)):
        if i and j:
            result[i,j].append(r)
    return list(result.values())


def main(file):
    terms = load(file)
    assert all(len(v)==20 and len(w)==20 for _,v,w in terms)
    candidates = []
    for modes in matrices(terms,5):
        patterns,counts = catalogue(modes)
        print('Points, lines, samples, patterns:',*counts,len(patterns),flush=True)
        candidates.append(patterns)
    best = len(terms)
    witness = None
    unfiltered = len(terms)
    rejected = []
    for b,c in product(*candidates):
        cells = groups((b,c))
        count = sum(len(g)==1 or len(basis(terms[i][0] for i in g))==len(g) for g in cells)
        unfiltered = min(unfiltered,count)
        if count>best:
            continue
        feasible = False
        for (h,e),(k,f) in product(candidates[0][b],candidates[1][c]):
            if not any(dot(x,y) for x,y in product(e,f)):
                continue
            feasible = True
            if dot(h,k) and (count<best or witness is None):
                witness = (h,k)
                break
        if feasible and count<best:
            best = count
            # Ensure the recorded pair is a witness for this bound.
            witness = next(((h,k) for (h,_),(k,_) in product(candidates[0][b],candidates[1][c])
                            if dot(h,k)),None)
        if not feasible and count<=47:
            rejected.append(count)
    print('Before compatibility:',unfiltered,'incompatible low counts:',sorted(rejected))
    print('Universal lower bound after merging proportional pairs:',best)
    assert witness is not None
    h,k = witness
    projected = restrict(terms,5,(h,),(k,))
    merged = {}
    for a,b,c in projected:
        b0,c0 = direction(b),direction(c)
        scale = next(x for x in b if x)*next(x for x in c if x)
        u = merged.setdefault((b0,c0),[0]*16)
        for i in range(16):
            u[i] += scale*a[i]
    scheme = [(u,b,c) for (b,c),u in merged.items() if any(u)]
    print('Attained:',len(scheme),'kernel lines:',h,k)
    assert len(scheme)==best
    return scheme


if __name__=='__main__':
    import argparse,json
    parser=argparse.ArgumentParser()
    parser.add_argument('seed',type=Path,nargs='?',default=Path(__file__).parent/'seeds'/'4x4x5-r61.json')
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    scheme=main(args.seed)
    if args.output:
        args.output.write_text(json.dumps(scheme,default=str)+'\n')
