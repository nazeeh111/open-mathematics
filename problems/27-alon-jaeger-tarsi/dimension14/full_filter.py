"""Derive the F5 (2,5) signatures from the output of dimension13/forests.cpp.

Run python3 full_filter.py CHARTS.txt. Only signature JSON goes to stdout.
D contains the forward coefficients and R the inverse coefficients of the
active forms; all rows sum to 1 after scaling the active evaluations to 1.
No (3,4) or (2,5) survivor is used as input.
"""
from collections import defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import json
import sys

P = 5


def affine_row(code, length):
    prefix = tuple(code // P**i % P for i in range(length-1))
    return prefix + ((1-sum(prefix)) % P,)


def read_charts(path):
    for line in path.read_text().splitlines():
        a,b,c,forward = map(int,line.split())
        if not all(0 <= k < 125 for k in (a,b,c)) or not 0 <= forward < 25**4:
            raise ValueError('Invalid forest encoding')
        d = tuple(affine_row(forward // 25**i % 25,3) for i in range(4))
        r = tuple(affine_row(k,4) for k in (a,b,c))
        yield d,r


def labellings(chart):
    d,r = chart
    for inputs in permutations(range(3)):
        for outputs in permutations(range(4)):
            yield (tuple(tuple(d[i][j] for j in inputs) for i in outputs),
                   tuple(tuple(r[j][i] for i in outputs) for j in inputs))


def normalize(vector):
    inv = pow(next(x for x in vector if x),-1,P)
    return tuple(x*inv % P for x in vector)


def in_span(target, generators):
    """Row-reduce generators, then test the target with the same pivots."""
    basis = {}

    def reduce(row):
        for j in sorted(basis):
            factor = row[j]
            if factor:
                row = tuple((u-factor*v) % P for u,v in zip(row,basis[j]))
        return row

    for row in generators:
        reduced = reduce(row)
        if any(reduced):
            pivot = next(j for j,x in enumerate(reduced) if x)
            basis[pivot] = normalize(reduced)
    return not any(reduce(target))


def residual(d,r):
    return tuple((int(i==j)-sum(x*row[j] for x,row in zip(d[i],r))) % P
                 for i in range(len(d)) for j in range(len(d)))


def outer(h,g):
    return tuple(x*y % P for x in h for y in g)


def disjoint_space(size):
    # hg^t with disjoint supports and sum(g)=0 has every row off-diagonal
    # with zero row sum. Include all elementary differences spanning that space.
    for i in range(size):
        other = [j for j in range(size) if j!=i]
        for j in other[1:]:
            yield tuple(int(a==i)*(int(b==j)-int(b==other[0])) % P
                        for a in range(size) for b in range(size))


def compatible_directions(chart, lookup):
    d,r = chart
    options = defaultdict(dict)
    for i in range(4):
        others = [j for j in range(4) if j!=i]
        for code in range(25):
            # m_j = -g_j/g_i; the last coefficient is fixed by sum(g)=0.
            m = affine_row(code,3)
            forward = tuple(tuple((row[j]+row[i]*v) % P for j,v in zip(others,m))
                            for row in r) + (m,)
            for backward,orbit in lookup.get(forward,()):
                if not all((row[k]+row[3]*d[i][k]) % P == d[j][k]
                           for j,row in zip(others,backward) for k in range(3)):
                    continue
                # The successor's last inverse column recovers h_j/h_i.
                h,g = [1]*4,[1]*4
                for j,row,v in zip(others,backward,m):
                    h[j],g[j] = row[3], -v % P
                pair = normalize(h),normalize(g)
                existing = options[pair].setdefault(i,orbit)
                if existing != orbit:
                    raise ValueError('Inconsistent successor for a fixed direction and pivot')

    # Every index at which h_i g_i is nonzero is an available exchange.
    return [(outer(h,g),set(successors.values()))
            for (h,g),successors in options.items()
            if all(not h[j]*g[j] or j in successors for j in range(4))]


def three_four_closure(charts):
    reps = []
    orbit = {}
    for chart in charts:
        if chart in orbit:
            continue
        label = len(reps)
        reps.append(chart)
        for other in labellings(chart):
            orbit[other] = label
    lookup = defaultdict(list)
    for (d,r),label in orbit.items():
        lookup[d].append((r,label))
    options = [compatible_directions(chart,lookup) for chart in reps]
    common = list(disjoint_space(4))
    live = set(range(len(reps)))
    while True:
        kept = set()
        for i in live:
            cols = [v for v,successors in options[i] if successors <= live]
            if in_span(residual(*reps[i]),common+cols):
                kept.add(i)
        print(f'(3,4) orbit closure: {len(live)} -> {len(kept)}',file=sys.stderr)
        if kept == live:
            return [reps[i] for i in sorted(live)]
        live = kept


def swap_inputs(rows):
    return tuple(((1-t) % P,v,u) for t,u,v in rows)


def canonical(rows):
    return min(tuple(sorted(rows)),tuple(sorted(swap_inputs(rows))))


def incoming_diagonals(survivors):
    # Returning from (3,4) to (2,5), designate the third active input as the
    # form moved to the output side. Consider every assignment of the labels.
    labelled = set(other for chart in survivors for other in labellings(chart))
    directions = defaultdict(set)
    for d,r in labelled:
        # The two vectors of the outer product at the exchanged coordinate.
        h = tuple(row[2] for row in d) + (1,)
        g = tuple(-v % P for v in r[2]) + (1,)
        diagonal = tuple(x*y % P for x,y in zip(h,g))
        for t,u,v in product(range(P),repeat=3):
            rows = tuple(((d[i][0]+d[i][2]*t) % P,
                          (r[0][i]-u*r[2][i]) % P,(r[1][i]-v*r[2][i]) % P)
                         for i in range(4)) + ((t,u,v),)
            representative = canonical(rows)
            for ordering in permutations(range(5)):
                permuted = tuple(rows[j] for j in ordering)
                if permuted == representative or swap_inputs(permuted) == representative:
                    # Equal triples must carry along *all* permutations of
                    # their incident directions. Common scaling is immaterial.
                    directions[representative].add(tuple(diagonal[j] for j in ordering))
    return directions


def pivot(rows, i, column):
    if column == 1:
        rows = swap_inputs(rows)
    t,u,v = rows[i]
    inv_t,inv_u = pow(t,-1,P),pow(u,-1,P)
    new = [(inv_t,inv_u,v*inv_u % P) if i==j else
           (s*inv_t % P,-x*inv_u % P,(y-v*inv_u*x) % P)
           for j,(s,x,y) in enumerate(rows)]
    return canonical(new)


def two_five_closure(survivors):
    incoming = incoming_diagonals(survivors)
    # With no balancing exchange there are no overlapping exterior products
    # in the diagonal identity. Such charts have residual diagonal zero.
    local = [(t,u,v) for t,u,v in product(range(P),repeat=3)
             if (t*u+(1-t)*v) % P == 1]
    live = {canonical(rows) for rows in combinations_with_replacement(local,5)
            if sum(x[1] for x in rows) % P == sum(x[2] for x in rows) % P == 1}
    for rows, diagonal_generators in incoming.items():
        diagonal = tuple((1-t*u-(1-t)*v) % P for t,u,v in rows)
        if in_span(diagonal,diagonal_generators):
            live.add(rows)
    while True:
        kept = {rows for rows in live
                if all(pivot(rows,i,j) in live for i,(t,u,v) in enumerate(rows)
                       for j,available in enumerate((t*u,((1-t) % P)*v)) if available)}
        print(f'(2,5) pivot closure: {len(live)} -> {len(kept)}',file=sys.stderr)
        if kept == live:
            return sorted(live)
        live = kept


def signature(chart):
    counts = [sum(row[0]==t for row in chart) for t in range(P)]
    return tuple(sorted(counts[:2])+sorted(counts[2:]))


if __name__ == '__main__':
    charts = list(read_charts(Path(sys.argv[1])))
    final = two_five_closure(three_four_closure(charts))
    print(json.dumps(sorted({signature(chart) for chart in final})))
