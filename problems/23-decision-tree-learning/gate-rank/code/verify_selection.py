"""Independent finite checks for the selection inequality and the scan.

The Boolean polynomial coefficients are integers computed directly
from the truth table by differences. All interval tests use integers.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import product

import stages
from trees import bits, demand
from verify import functions
from verify_gates import direct_primes
from verify_pair_votes import emit


def variables(rows):
    x = 0
    for p in rows:
        x |= p
    return x


def difference(table, n):
    a = list(table)
    for i in bits((1 << n)-1):
        for j in range(len(a)):
            if j & i:
                a[j] -= a[j^i]
    return a


def prune(rows, selected, z, coef, stats):
    """Test all mark sets and the deletion rule, including outside rows."""
    edges = [(p,q) for v in rows for p in selected if p != v and p & z[v]
             for q in selected if q != v and q & ((v & ~p) & -(v & ~p))]
    demand(all(p != q for p,q in edges), 'loop')
    for pattern in range(1 << len(selected)):
        marked = {v for i,v in enumerate(selected) if pattern >> i & 1}
        drop = set()
        for v in rows:
            if not v & ~variables(marked-{v}):
                drop.update(p for p in marked if p!=v and p&z[v])
        kept = marked-drop
        support = variables(kept)
        demand(all(any(p==i and q in marked for p,q in edges) for i in drop),
               'missing charge')
        demand(all(v & ~variables(kept-{v}) for v in rows), 'unseparated row')
        demand(not kept or coef[support] == (-1)**(len(kept)+1), 'coefficient')
        stats['marks'] += 1
        stats['canceled'] += len(drop)


def paths(rows, costs, coef, stats, degree, d):
    # Every choice of a killing position. The tie between equal row
    # prices is fixed. An edge here need not be an actual probe history.
    def descend(live, selected, z):
        if live:
            p = min(live, key=lambda v: (costs[v], v))
            for bit in bits(p):
                nxt = tuple(v for v in live if not v & bit)
                pins = {v:bit for v in live if v&bit}
                descend(nxt, selected+(p,), z | pins)
            return
        stats['deletions'] += 1
        price = sum(costs[p] for p in selected)
        load = sum(costs[p] for v in rows for p in selected if p != v and p&z[v])
        demand(load <= d*d*price and price <= 4*d**4*degree, 'deletion bound')
        stats['above_degree'] += int(price > degree)
        prune(rows, selected, z, coef, stats)
    descend(rows, (), {})


def census():
    for n in range(1, 5):
        stats = Counter()
        for f in functions(n):
            tab = tuple(f >> j & 1 for j in range(1 << n))
            rows = tuple(sorted(direct_primes(tab,1)))
            if not rows or not rows[0]:
                continue
            coef = difference(tab, n)
            d = max(sum(bool(j & v) for v in rows) for j in bits(variables(rows)))
            for weights in product((0,1,3),repeat=n):
                costs = [sum(weights[i] for i in range(n) if (x>>i)&1)
                         for x in range(1 << n)]
                deg = max(costs[x] for x in range(1 << n) if coef[x])
                paths(rows, costs, coef, stats, deg, d)
                # For binary exposure scores, including the zero profile,
                # independently enumerate every feasible minimum.
                for S in range(1 << n):
                    score = [int(not v & ~S) for v in rows]
                    if all(u<=costs[v] for u,v in zip(score,rows)):
                        demand(sum(score) <= 4*d**5*deg, 'dual bound')
                        stats['dual'] += 1
                stats['weights'] += 1
            stats['tables'] += 1
        emit(n=n, **stats)


def scan_case(p, price, T, N, q, stats):
    total = lambda mask: sum(price[i] for i in bits(mask))
    scope = variables(p)
    D = max(sum(bool(i & r) for r in p) for i in bits(scope))
    C = 4*D**5
    A = 1+D+D*D*C
    for word in range(scope+1):
        z = o = 0
        charged = {}
        while True:
            live = [v for v in p if not z&v]
            if not live or any(not v & ~o for v in live):
                break
            allowed = [v for v in live if total(v)<T and
                       all(any(m&i and total(m)*q*q > total(v)*N*N
                               for m in live) for i in bits(v))]
            choice = min(allowed,key=lambda v: (total(v),v),default=None)
            demand(stages.first(p,z,o,total,T,N*N,q*q)==choice, 'scan mismatch')
            if choice is None:
                def residual(x):
                    return max([0]+[min(T*N*N,total(m)*q*q) for m in live if x&m])
                for v in p:
                    demand(min(residual(i) for i in bits(v)) <= total(v)*N*N,
                           'residual minimum')
                demand(sum(min(T*N*N,total(m)*q*q) for m in live) <= C*N**3,
                       'residual rows')
                break
            stats['attempts'] += 1
            for i in bits(choice & ~o):
                if i & word:
                    o |= i
                    if any(not v&~o for v in live):
                        break
                else:
                    z |= i
                    m = max((v for v in live if v&i), key=total)
                    demand(m not in charged and total(m)*q*q>total(choice)*N*N,
                           'stale witness')
                    charged[m] = total(choice)
                    stats['failed'] += 1
                    break
            demand(total(o|z) <= A*q, 'unfinished prefix')
            for v in p:
                def exposure(i):
                    return max([0]+[u for m,u in charged.items() if m&i])
                demand(min(exposure(i) for i in bits(v)) <= total(v), 'first failure')
            stats['pins'] += o.bit_count()
            if 0 in [v & ~o for v in live]:
                break
        stats['words'] += 1


def scans():
    for rows in [(3, 13, 50), (3, 12, 21, 42), (3, 5, 14, 25, 50), (3, 12, 48, 85, 170)]:
        demand(all(v==w or v&w != v for v in rows for w in rows), 'input antichain')
        stats = Counter()
        for delta in (1,3,9):
            price = {i: (1 if i < 16 else delta) for i in bits(variables(rows))}
            N = sum(price.values())
            for T in (2,3,4,6):
                for q in sorted({N,N-1,N//2, max(1,N//3)}):
                    scan_case(rows,price,T,N,q,stats)
                    stats['weights'] += 1
        emit(rows=rows, **stats)


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('mode', choices=('census','scan'))
    {'census':census,'scan':scans}[cli.parse_args().mode]()
