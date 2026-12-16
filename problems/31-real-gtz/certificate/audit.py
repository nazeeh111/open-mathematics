"""Replay the emitted integer combinations with independent sparse rows."""
import gzip
import sys
from collections import Counter
from itertools import product
from pathlib import Path

D = 2**20
N = D*D
ONE = 0


def p(i):
    return 19+i if i else ONE


def at(i, j):
    return 1+3*(i%3)+j%3


def flip(i):
    return (i+10)%20


top = {0,1,2}
labels = [top] + [(top-{j}) | {3+i} for i,j in product(range(3), repeat=2)]
labels += [set(range(6))-s for s in labels]
distance = [[3-len(a&b) for b in labels] for a in labels]
masks = [set(range(10))]
for kind in range(3):
    for r,c in product(range(3), repeat=2):
        s = {0}
        for i,j in product(range(3), repeat=2):
            if (i==r or j!=c, i!=r or j==c, i!=r or j!=c)[kind]:
                s.add(at(i,j))
            if i!=r and j!=c:
                s.add(at(i,j)+10)
        masks.append(s)


def require_index(i, count):
    if not 0 <= i < count:
        raise ValueError(f"index {i} outside 0..{count-1}")


def validate(t, a):
    if t in (7, 8):
        require_index(a, 4)
    elif t in (4, 5, 6):
        require_index(a-1, 9)
    elif 0 <= t < 13 or t in (14, 1000, 1100, 1200):
        require_index(a, 20)
    elif t in (13, 2000, 3000):
        require_index(a, {13: 28, 2000: 72, 3000: 48}[t])
    elif not 1300 <= t < 1320:
        raise ValueError(f"unknown tag {t}")


def terms(x,t,a):
    validate(t, a)
    lo,hi,yes,no = x
    if t == 0:
        return [(a,1)]
    if t in (1,2,3):
        return [(0,1),(a if t==1 else p(a),1 if t==2 else -1)]
    if t in (4,5,6) and 1 <= a <= 9:
        if t == 4:
            return [(1,1),(a,-1)]
        return [(p(1),1),(p(a),1 if t==6 else -1)]
    if t in (7,8):
        i,j = [(1,2),(2,3),(2,4),(4,7)][a]
        return [(i,1),(j,-1)] if t==7 else [(p(i),1),(p(j),-1)]
    if t in (9,10,11,12):
        if (t==10 and a not in yes) or (t>10 and a not in no):
            raise ValueError("unavailable score alternative")
        coefficients = [(-125,25,0,1),(-125,25,-5,1),(-10,1,0,0),(-25,0,1,0)][t-9]
        return [(j,coefficients[k]) for j,k in enumerate(distance[a])]
    if t == 14:
        if a not in no:
            raise ValueError("reverse score outside the second branch")
        return [(j, (-1)**k * 5**(3-k)) for j, k in enumerate(distance[a])]
    if t == 13:
        if not masks[a] <= yes:
            raise ValueError("unsupported local estimate")
        return [(0,-1)]+[(i,160000) for i in set(range(20))-masks[a]]
    if t == 1100:
        return [(p(a),D),(0,-lo[a])]
    if t == 1200:
        return [(p(a),-D),(0,hi[a])]
    if t == 1000:
        return [(a,-N),(p(a),D*(lo[a]+hi[a])),(0,-lo[a]*hi[a])]
    if 1300 <= t < 1320:
        i = t-1300
        return [(i,N),(p(i),-2*D*a),(0,a*a)]

    def plane(i,j,upper,corner):
        u = (lo,hi)[corner][i]
        v = (lo,hi)[corner^upper][j]
        s = 1 if upper else -1
        return [(p(j),s*u*D),(p(i),s*v*D),(0,-s*u*v)]

    if t == 2000:
        k,h = a//8,(a>>2)&1
        i,j = divmod(k,3)
        return ([(p(11+k),-N if h else N)]
                +plane(at(i+1,j+1),at(i+2,j+2),h,(a>>1)&1)
                +plane(at(i+1,j+2),at(i+2,j+1),1-h,a&1))
    if t == 3000:
        i,h = a//16,(a>>3)&1
        out = [(p(10),-N if h else N)]
        for j in range(3):
            k = at(i,j)
            out.extend(plane(k,flip(k),h,(a>>j)&1))
        return out
    raise ValueError((t,a))

def verify(lines, start=None):
    stats = Counter()
    numbered = enumerate(lines,1)

    def equation(x,args,goal):
        if len(args)%3:
            raise ValueError("unfinished row")
        coeff = [0]*39
        mass = 0
        for i,v in goal:
            coeff[i] += v
            mass += abs(v)
        for t,a,w in zip(*[iter(args)]*3):
            if w<0:
                raise ValueError("negative multiplier")
            for i,v in terms(x,t,a):
                coeff[i] += v*w
                mass += abs(v*w)
        if any(coeff) or mass >= 2**112:
            raise ValueError(f"incorrect equation {coeff} with mass {mass}")
        stats['terms'] += len(args)//3
        stats['equations'] += 1
        stats['mass_bits'] = max(stats['mass_bits'], mass.bit_length())

    def walk(x,depth):
        stats['depth'] = max(stats['depth'],depth)
        line,raw = next(numbered)
        try:
            op,*xs = raw.split()
            xs = list(map(int,xs))
            lo,hi,yes,no = x
            if op=='L':
                stats['leaves'] += 1
                equation(x,xs,[(0,1)])
                return
            if op=='A':
                stats['alternatives'] += 1
                i, = xs
                require_index(i,20)
                walk((lo,hi,yes|{i},no),depth+1)
                walk((lo,hi,yes,no|{i}),depth+1)
                return
            if op=='S':
                stats['splits'] += 1
                i,m = xs
                require_index(i,20)
                l,h = lo.copy(),hi.copy()
                l[i],h[i] = m,m
                walk((lo,h,yes,no),depth+1)
                walk((l,hi,yes,no),depth+1)
                return
            if op=='B':
                l,h = lo.copy(),hi.copy()
                changed = set()
                while op=='B':
                    stats['bounds'] += 1
                    i,side,m,*w = xs
                    require_index(i,20)
                    require_index(side,2)
                    if (i,side) in changed:
                        raise ValueError("duplicate bound")
                    changed.add((i,side))
                    c = 2**64 if side else -2**64
                    equation(x,w,[(p(i),D*c),(0,-m*c)])
                    (l,h)[side][i] = m
                    line,raw = next(numbered)
                    op,*xs = raw.split()
                    xs = list(map(int,xs))
                if op!='E' or xs:
                    raise ValueError("unterminated batch")
                walk((l,h,yes,no),depth)
                return
            raise ValueError(op)
        except ValueError as exc:
            raise RuntimeError(f"line {line}: {exc}") from exc

    lower = [-D]*20
    lower[0],lower[1] = D,770048
    for i in (2,3,4,7):
        lower[i]=0
    walk(start or (lower,[D]*20,{0,1},set()),0)
    if next(numbered,None) is not None:
        raise ValueError("trailing data")
    return dict(stats)


def checkpoint(f):
    """Diagnostic for a saved subtree. Its starting state is unproved."""
    lo, hi, flags = zip(*(map(int, row.split(',')) for row in next(f).strip().rstrip(';').split(';')))
    if len(lo) != 20:
        raise ValueError("checkpoint header")
    int(next(f))
    yes = {i for i,t in enumerate(flags) if t==1}
    no = {i for i,t in enumerate(flags) if t==2}
    return list(lo), list(hi), yes, no


if __name__ == '__main__':
    src = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('cover.txt.gz')
    with (gzip.open if src.suffix=='.gz' else open)(src,'rt',encoding='ascii') as f:
        if src.suffix == '.proof':
            print("Subtree only", verify(f, checkpoint(f)))
        else:
            print("Full initial domain", verify(f))
