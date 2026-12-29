"""Compare every fixed permutation and unrestricted trees on small increasing tables."""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import permutations
from math import factorial

from pivot_order import best_order, frontier, optimum, output, permute, truth, walk
from trees import bits, demand, predict, summary
from verify_lookahead import tables
from verify_matroid import emit, optimum as ordinary


def pairs(word):
    # ABD, CD, BE, ACE in increasing bit order A through E.
    a,b,c,d,e = (word >> j & 1 for j in range(5))
    return (c & d) | (b & e) | (a & ((b & d) | (c & e)))


def code(node):
    if isinstance(node, int):
        return str(node)
    return 'ABCDE'[node.bit.bit_length()-1]+code(node.low)+code(node.high)


def compare_small(n):
    words = tuple(bits((1 << n)-1))
    errors = range(1+(1 << n)//8)
    gaps = [0]*len(errors)
    seen = set()
    classes = 0
    for f in tables(n):
        if f in seen:
            continue
        orbit = {permute(f,p) for p in permutations(words)}
        demand(not seen & orbit and f in orbit, 'overlapping orbits')
        seen.update(orbit)
        classes += 1
        demand(ordinary(n, f) == optimum(n, f, 'free', 0), 'ordinary optimum')
        def lookup(word):
            return f >> word & 1

        allowed = direct((), lookup, n)
        demand(all(optimum(n, f, 'free', j) == value
                   for j, value in enumerate(allowed)), 'all unrestricted budgets')
        # Compare every distinct relabeling using the identity order.
        for g in sorted(orbit):
            wanted = direct(words, lambda x: g >> x & 1, n)
            demand(all(optimum(n, g, 'pivot', j) == value
                       for j, value in enumerate(wanted)), 'all constrained budgets')
        for d in errors:
            best = optimum(n, f, 'free', d)
            constrained = min(optimum(n, g, 'pivot', d) for g in orbit)
            demand(best <= constrained, 'impossible optimum')
            gaps[d] += len(orbit)*int(best < constrained)
    demand(seen == set(tables(n)), 'enumeration')
    emit(test='census', n=n, tables=len(seen), orbits=classes, strict=gaps)


def direct(order, f, n=5):
    # Independent recurrence on the original words without table splitting.
    # Index the minimum error by the permitted number of leaves.
    @cache
    def solve(xs, free):
        ones = sum(f(x) for x in xs)
        stop = min(ones, len(xs)-ones)
        cost = [len(xs)+1, stop]
        if not stop:
            return (1, 0)
        choices = free
        if order:
            path = min(xs)
            for i in order:
                if i in free:
                    path |= i
                    if f(path):
                        choices = (i,)
                        break
        for i in choices:
            rest = tuple(j for j in free if i != j)
            a = solve(tuple(x for x in xs if not x&i), rest)
            b = solve(tuple(x for x in xs if x&i), rest)
            top = len(a)+len(b)-2
            while len(cost) <= top:
                cost.append(len(xs)+1)
            for l in range(1, len(a)):
                for r in range(1, len(b)):
                    cost[l+r] = min(cost[l+r], a[l]+b[r])
        for j in range(2, len(cost)):
            cost[j] = min(cost[j],cost[j-1])
        return tuple(cost)
    size = 1 << n
    result = solve(tuple(range(size)), tuple(bits(size-1)))
    return [next(j for j in range(1,len(result)) if result[j]<=d) for d in range(1+size//2)]


def example():
    f = truth(5, pairs)
    demand(f == 4243388416, 'formula')
    counts = Counter()
    starts = Counter()
    full = tuple(bits(31))
    free = direct((), pairs)
    demand(free == [optimum(5,f,'free',d) for d in range(17)], 'unrestricted recurrence')
    ordinary_tree = output(f,full,policy='free')
    demand(summary(ordinary_tree)[0] == 10 and all(predict(ordinary_tree,x)==pairs(x)
                                                  for x in range(32)), 'free tree')
    for p in permutations(full):
        g = permute(f, p)
        costs = [optimum(5,g,'pivot',d) for d in range(17)]
        demand(costs == direct(p, pairs), 'independent pivot recurrence')
        tree = output(f,p)
        starts[tree.bit] += 1
        counts[costs[0]] += 1
        for x in range(32):
            node = tree
            for bit, y, value in walk(pairs, x, p):
                demand(not y & bit and not pairs(y) and pairs(y | bit), 'pivotal edge')
                demand(node.bit == bit, 'different pivot')
                node = node.high if value else node.low
            demand(node == pairs(x), 'leaf')
        for j in range(1,17):
            stopped = output(f,p,j)
            wrong = sum(predict(stopped,x)!=pairs(x) for x in range(32))
            demand(summary(stopped)[0] == costs[j] and wrong <= j, 'early stops')
            demand((wrong, costs[j]) in frontier(5, g, 'pivot'), 'dominated stop')
    price, order = best_order(5,f,0)
    demand(price == 11 and sum(counts.values()) == factorial(5), 'best global order')
    emit(test='two matchings', truth=f, counts=sorted(counts.items()), free=code(ordinary_tree),
         first=sorted(starts.items()), best=code(output(f,order)), order=order,
         curve=free, optimum=price)


def browser_table():
    """All minimizing trees used in the public five-bit comparison."""
    from json import dumps
    f = truth(5, pairs)
    coordinates = tuple(bits(31))
    cases = {'ordinary': [code(output(f, coordinates, j, 'free')) for j in range(17)]}
    for order in permutations(coordinates):
        label = ''.join('ABCDE'[i.bit_length()-1] for i in order)
        cases[label] = [code(output(f, order, j)) for j in range(17)]
    print(dumps(cases, sort_keys=True))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['census','example','browser'])
    parser.add_argument('--bits', type=int, choices=range(6))
    args = parser.parse_args()
    if args.mode != 'census':
        demand(args.bits is None, 'unused dimension')
        (example if args.mode == 'example' else browser_table)()
    else:
        for n in range(6) if args.bits is None else (args.bits,):
            compare_small(n)
