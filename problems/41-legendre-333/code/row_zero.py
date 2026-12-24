"""The four remaining non-invariant centered templates at weight 18."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product

import row37
import check_pair

if not __debug__:
    raise SystemExit("Use Python with assertions enabled.")


def arrangements(weights, large):
    ones = [i for i, n in enumerate(weights) if abs(n) == 1]
    elevens = [i for i, n in enumerate(weights) if abs(n) == 11]
    assert len(ones) == 10+2*large and len(elevens) == 4-large
    base = [{1: 0, 5: 2, 11: 3, 13: 5}[abs(x)] for x in weights]
    for unit in combinations(ones[1:], 5+large):
        for eleven in combinations(elevens, large):
            v = base.copy()
            for i in unit:
                v[i] = 1
            for i in eleven:
                v[i] = 4
            yield tuple(v)


def columns(w):
    def term(i, d):
        j = i-i%9
        return (1 if w[i] > 0 else -1)*(w[j+(i-d)%9]-w[j+(i+d)%9])
    return tuple(tuple(term(i, d) for d in range(1,5)) for i in range(18))


@lru_cache(maxsize=256)
def oriented(vec, indices):
    terms = [vec[i] for i in indices]
    return [(s, tuple(sum(a*b for a,b in zip(s, y)) % 37 for y in zip(*terms)))
            for s in product((-1,1), repeat=len(indices))]


def make_pairs(keys, t):
    out = set()
    for a, b in keys:
        if t == 0:
            if not any(row37.moment(x, 5) for x in (a,b)):
                continue
            out.update(((a,b), (b,a)))
        else:
            assert row37.fixed(a) and row37.fixed(b)
            for j in range(1,19):
                out.add(tuple(min(row37.scale(x,j), row37.scale(x,-j)) for x in (a,b)))
    return sorted(out)


@lru_cache(maxsize=40000)
def scaled(v, k):
    return tuple((k*a) % 37 for a in v)


def shifts(roles, t):
    return tuple(i for i, r in enumerate(roles) if r == t)


def extensions(roles, vec, ones, alpha, beta):
    table = defaultdict(list)
    for signs, v in ones:
        table[scaled(v, alpha)].append(signs)
    for signs, w in oriented(vec, shifts(roles, 1)):
        for f in table.get(scaled(w, -beta), ()):
            yield f, signs


@lru_cache(None)
def third(pair):
    return tuple(row37.moment(a, 3) for a in pair)


def third_list(roles, vec, group, t):
    a = oriented(vec, shifts(roles, t))
    b = oriented(vec, shifts(roles, t+1))
    for pair in group:
        c, d = third(pair)
        for x, y in a:
            for z, v in b:
                yield tuple((c*i+d*j)%37 for i,j in zip(y,v)), (pair, x, z)


def expand(rows, roles, weights):
    words = [[0]*333 for _ in range(2)]
    for k, (pair, s, t) in enumerate(rows):
        for h in range(2):
            for i, orient in zip(shifts(roles,2*k+h), (s,t)[h], strict=True):
                row = [(-1 if pair[h] >> ((orient*j)%37) & 1 else 1) *
                       (1 if weights[i]>0 else -1) for j in range(37)]
                assert sum(row) == weights[i]
                for j,y in enumerate(row):
                    words[i//9][(37*(i%9)+297*j)%333] = y
    return words


def run(profiles):
    catalogues = [make_pairs([(a,b) for a,b in pairs
                     if not any(row37.moment(f,k) for f in (a,b) for k in (2,4))],t)
                  for t,pairs in enumerate(row37.read())]
    assert list(map(len,catalogues)) == [8,72,24]
    fives = {p: tuple(row37.moment(x,5) for x in p) for p in catalogues[0]}
    assert all(all(q)for q in fives.values())
    assert all(row37.moment(x,5)==0 for g in catalogues[1:]for p in g for x in p)
    book = []
    for j,w in enumerate(profiles):
        vec = columns(w)
        total, passed, raw = 0, 0, 0
        cnt = Counter()
        for roles in arrangements(w,j>=4):
            i1 = shifts(roles,0)
            ones = oriented(vec,i1)
            rest = None
            for p in catalogues[0]:
                total += 1 << (2*len(i1))
                for x,y in extensions(roles,vec,ones,*fives[p]):
                    passed += 1
                    if rest is None:
                        rest = defaultdict(list)
                        if j<4:
                            rest[(0,)*4] = [()]
                        else:
                            for v,t in third_list(roles,vec,catalogues[2],4):
                                rest[v].append((t,))
                    first = next(v for u,v in ones if u==x)
                    second = next(v for u,v in oriented(vec,shifts(roles,1)) if u==y)
                    a,b = third(p)
                    for v,t in third_list(roles,vec,catalogues[1],2):
                        goal = tuple((-c-a*d-b*e)%37 for c,d,e in zip(v,first,second))
                        for last in rest.get(goal, ()):
                            raw += 1
                            array = expand(((p,x,y),t)+last,roles,w)
                            report = check_pair.check(array)
                            assert report['sums']==[1,1]
                            if report['accepted']:
                                print('solution',array,flush=True)
                                raise SystemExit(9)
                            cnt[min(report['failed_lags'])] += 1
        assert sum(cnt.values())==raw
        row = [total,passed,raw,sorted(cnt.items())]
        print(j,row,flush=True)
        book.append(row)
    return book
