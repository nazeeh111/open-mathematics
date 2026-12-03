"""Maximum paired-arc change from pinned path profiles of regular substitutions."""
from functools import lru_cache
from itertools import product
from pathlib import Path
from math import prod
from random import Random
from runpy import run_path

HERE = Path(__file__).resolve().parent
certificate = run_path(str(HERE/'min-pivot-search-cert.py'))
leaf_profile = certificate['endpoint_profiles']
circle = certificate['circle']


@lru_cache(None)
def leaf(rows):
    h,front,back = leaf_profile(rows)
    return tuple(h),tuple(map(tuple,front)),tuple(map(tuple,back))


@lru_cache(None)
def independent_seeds(n):
    rows = circle(n)
    rng = Random(n)
    choices = set()
    for it in range(9):
        choices.add(leaf(tuple(rows)))
        for _ in range(17*n):
            i,j,k = rng.sample(range(n),3)
            if rows[i]>>j&1 and rows[j]>>k&1 and rows[k]>>i&1:
                rows[i] ^= (1<<j)|(1<<k)
                rows[j] ^= (1<<k)|(1<<i)
                rows[k] ^= (1<<i)|(1<<j)
    return sorted(choices)


def advantage(weights):
    n = len(weights)
    total = sum(weights)
    diff = 2*sum(sorted(weights,reverse=True)[:n//2])-total
    assert not diff%2 and n%2
    return diff//2,total


def triangle_scores(blocks):
    h,front,back = zip(*blocks)
    n = [len(a) for a in front]
    scores = [[0]*z for z in n]
    for s in range(3):
        c = [0]*3
        for size in range(1,sum(n)+1):
            e = (s+size-1)%3
            c[e] += 1
            if c[e]>n[e]:break
            fs = h[(s+1)%3][c[(s+1)%3]]*h[(s+2)%3][c[(s+2)%3]]
            fe = h[(e+1)%3][c[(e+1)%3]]*h[(e+2)%3][c[(e+2)%3]]
            for u in range(n[s]):scores[s][u] += fs*front[s][u][c[s]]
            for v in range(n[e]):scores[e][v] += fe*back[e][v][c[e]]
    return sum(scores,[])


def tower_profile(blocks):
    # G generates nonempty quotient words. For front/back profiles, distinguish
    # the block in which the first word starts or the last word finishes.
    h,fr,bk = zip(*blocks)
    shape = [len(q) for q in h]
    n = sum(shape)-3
    offsets = [shape[1]*shape[2],shape[2],1]
    cells = shape[0]*shape[1]*shape[2]
    states = list(product(*map(range,shape)))
    products = [[h[(i+1)%3][r[(i+1)%3]]*h[(i+2)%3][r[(i+2)%3]] for i in range(3)]
                for r in states]
    prev = [0]*cells
    prev[0] = 1
    total = [1]
    ff,bb = [[0]*(n+1) for _ in range(n)],[[0]*(n+1) for _ in range(n)]
    for k in range(1,n+1):
        curr = [0]*cells
        # Numerator coefficients of G^k with first/last block distinguished.
        f = [[0]*cells for _ in range(3)]
        b = [[0]*cells for _ in range(3)]
        fa = [[0]*q for q in shape]
        ba = [[0]*q for q in shape]
        for ix,r in enumerate(states):
            if sum(r)<k:continue
            diag=all(r)
            for j in range(3):
                if not r[j]:continue
                v = prev[ix-offsets[j]]
                u = v
                jp,jm = (j+1)%3,(j+2)%3
                if r[jp]:v += prev[ix-offsets[j]-offsets[jp]]
                if r[jm]:u += prev[ix-offsets[j]-offsets[jm]]
                if diag:
                    prev_ix=ix-sum(offsets)
                    v += prev[prev_ix]+f[j][prev_ix]
                    u += prev[prev_ix]+b[j][prev_ix]
                f[j][ix],b[j][ix]=v,u
                curr[ix]+=v
                fa[j][r[j]] += products[ix][j]*v
                ba[j][r[j]] += products[ix][j]*u
        start=0
        for j in range(3):
            for v in range(shape[j]-1):
                ff[start+v][k]=sum(a*z for a,z in zip(fa[j],fr[j][v]))
                bb[start+v][k]=sum(a*z for a,z in zip(ba[j],bk[j][v]))
            start+=shape[j]-1
        total.append(sum(row[k] for row in ff))
        assert total[k] == sum(row[k] for row in bb)
        prev=curr
    return tuple(total),tuple(map(tuple,ff)),tuple(map(tuple,bb))


class QuotientWords:
    def __init__(self, rows, sizes):
        self.sizes = sizes
        q = len(sizes)
        places = [1]
        for n in sizes:
            places.append(places[-1]*(n+1))
        self.visits = [tuple((ix//p) % (n+1) for p,n in zip(places,sizes))
                       for ix in range(places[-1])]
        def endings(g):
            pred = [[u for u in range(q) if g[u]>>j&1] for j in range(q)]
            table = [[0]*q for _ in self.visits]
            for ix,r in enumerate(self.visits):
                for j,c in enumerate(r):
                    if c:
                        prev = table[ix-places[j]]
                        table[ix][j] = int(ix==places[j]) + sum(prev[u] for u in pred[j])
            return table
        self.end = endings(rows)
        self.start = endings([((1<<q)-1) ^ (1<<j) ^ row for j,row in enumerate(rows)])
        self.cache = {}

    def scores(self, blocks):
        h,fr,bk = zip(*blocks)
        if h not in self.cache:
            fa = [[0]*(n+1) for n in self.sizes]
            ba = [[0]*(n+1) for n in self.sizes]
            for ix,r in enumerate(self.visits):
                value = prod(v[c] for v,c in zip(h,r))
                for j,c in enumerate(r):
                    if c and (self.start[ix][j] or self.end[ix][j]):
                        other = value // h[j][c]
                        fa[j][c] += self.start[ix][j]*other
                        ba[j][c] += self.end[ix][j]*other
            self.cache[h] = fa,ba
        fa,ba = self.cache[h]
        return [sum(x*y for x,y in zip(fa[j],start)) + sum(x*y for x,y in zip(ba[j],end))
                for j in range(len(h)) for start,end in zip(fr[j],bk[j])]


def weighted_cases():
    observed = []
    for line in (HERE/'regular-sign-bases.txt').read_text().splitlines():
        prefix, data = line.split(' rows')
        q,*sizes = map(int,prefix.split())
        rows = list(map(int,data.split()))
        assert all(sum(w if row>>i&1 else -w for i,w in enumerate(sizes) if i!=j)==0
                   for j,row in enumerate(rows))
        candidates = []
        for m in sizes:
            if m==1:
                candidates.append([leaf((0,))])
                continue
            choices = independent_seeds(m)
            # Compare two structural extremes and both endpoint orientations.
            picks = [choices[0],choices[-1]]
            contrast = min(choices,key=lambda x: advantage([a[1]+b[1] for a,b in zip(x[1],x[2])])[0] /
                           -x[0][1])
            picks.extend((contrast,(contrast[0],contrast[2],contrast[1])))
            candidates.append(sorted(set(picks)))
        quotient = QuotientWords(rows,sizes)
        best=None; tests=0
        for blocks in product(*candidates):
            scores = quotient.scores(blocks)
            d,t = advantage(scores);tests+=1
            if best is None or d*best[1] > best[0]*t:
                best=d,t,scores
        describe('weighted',q,tests,best[2])
        observed.append((len(best[2]),best[0],best[1]))
    return observed


def describe(group,base,tests,scores):
    change,total=advantage(scores)
    # The displayed margin is 1 for a uniform endpoint distribution.
    from fractions import Fraction
    f=Fraction(-2*len(scores)*change,total)
    print(group,base,len(scores),tests,change,round(float(f),8),flush=True)


def best_mixture(options):
    best=None
    for i,j,k in product(range(len(options)),repeat=3):
        scores=triangle_scores((options[i],options[j],options[k]))
        d,t=advantage(scores)
        if best is None or d*best[1]>best[0]*t:
            best=(d,t,(i,j,k),scores)
    return best


def main():
    # Validate pinned recursion against an expanded nine-vertex tournament.
    h=leaf(tuple(circle(3)))
    rows=tuple((1 << (3*(i//3)+(i+1)%3)) | (7 << (3*((i//3+1)%3))) for i in range(9))
    assert tower_profile((h,h,h)) == leaf(rows)
    assert QuotientWords(circle(3),[3]*3).scores((h,h,h)) == triangle_scores((h,h,h))
    print('family base_order regular_order tests selected_exact_change normalized_margin')
    for n in (3,5,7,9,11):
        options=independent_seeds(n)
        d,t,idx,scores=best_mixture(options)
        describe('mixed',n,len(options)**3,scores)
        if n in (7,9):
            inner=tower_profile(tuple(options[i] for i in idx))
            sym=tower_profile((options[0],)*3)
            intermediate=[inner,sym]
            _,_,outer,ss=best_mixture(intermediate)
            describe('tower',n,8,ss)
            if n==7:
                root=tower_profile(tuple(intermediate[i] for i in outer))
                plain=tower_profile((sym,)*3)
                _,_,_,deep=best_mixture([root,plain])
                describe('tower',n,8,deep)
    weighted_cases()


if __name__ == '__main__':
    main()
