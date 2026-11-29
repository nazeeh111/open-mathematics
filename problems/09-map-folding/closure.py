"""Local noncrossing propagation and an independent exact extension search."""
from itertools import combinations
import random
import argparse
from strip_join import hinges


def locally_valid(n, rng):
    # In each unit block of the dual grid, three crease labels determine the
    # fourth by Maekawa parity. Sample all free labels independently.
    bits = {}
    for a, b, _ in hinges(3, n):
        bits[a, b] = rng.randrange(2)
    for r in range(2):
        for c in range(n-1):
            a = r*n+c
            bits[a+n, a+n+1] = 1 ^ bits[a, a+1] ^ bits[a, a+n] ^ bits[a+1, a+1+n]
    return ''.join(str(x) for x in bits.values())


def problem(n, bits):
    edges = list(hinges(3, n))
    if n < 1 or len(edges) != len(bits) or set(bits) - {'0', '1'}:
        raise ValueError('expected 5n-3 binary labels and n >= 1')
    arcs = [(a,b,s) if (int(x) ^ (sum(divmod(a,n)) % 2)) == 0 else (b,a,s)
            for (a,b,s), x in zip(edges,bits)]
    pairs = [(a,b,c,d) for (a,b,s),(c,d,t) in combinations(arcs,2) if s == t]
    return arcs, pairs


def maekawa(n, bits):
    labels = {(a, b): int(x) for (a, b, _), x in zip(hinges(3, n), bits)}
    for r in range(2):
        for c in range(n - 1):
            a = r*n + c
            incident = [(a, a+1), (a+n, a+n+1), (a, a+n), (a+1, a+1+n)]
            if sum(labels[e] for e in incident) % 2 == 0:
                return False
    return True


def close(n, arcs, pairs):
    size = 3*n
    reach = [0]*size
    for a,b,_ in arcs:
        reach[a] |= 1 << b
    # Four possible relative orders respecting both arrows and noncrossing.
    options = [[(a,b,c,d), (c,d,a,b), (a,c,d,b), (c,a,b,d)] for a,b,c,d in pairs]
    while True:
        old = reach.copy()
        for k in range(size):
            for i in range(size):
                if reach[i] >> k & 1:
                    reach[i] |= reach[k]
        if any(s >> i & 1 for i,s in enumerate(reach)):
            return None
        for group in options:
            allowed = [p for p in group if all(not (reach[y] >> x & 1)
                                               for x,y in combinations(p,2))]
            if not allowed:
                return None
            for x,y in combinations(allowed[0],2):
                if all(p.index(x) < p.index(y) for p in allowed[1:]):
                    reach[x] |= 1 << y
        if reach == old:
            return reach


def witness(n, arcs, pairs, reach):
    """Branch on a concrete crossing in a linear extension of the closure."""
    if reach is None:
        return None
    # Strict comparability implies strict containment of successor sets.
    order = sorted(range(3*n), key=lambda v: -reach[v].bit_count())
    rank = {v: k for k,v in enumerate(order)}
    for a,b,c,d in pairs:
        if (rank[a] < rank[c] < rank[b] < rank[d] or
                rank[c] < rank[a] < rank[d] < rank[b]):
            for choice in [(a,b,c,d), (c,d,a,b), (a,c,d,b), (c,a,b,d)]:
                added = [(x,y,None) for x,y in zip(choice, choice[1:])]
                branch = arcs + added
                result = witness(n, branch, pairs, close(n, branch, pairs))
                if result is not None:
                    return result
            return None
    return order


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('n', type=int)
    p.add_argument('--samples', type=int, default=500)
    p.add_argument('--bits', help='explicit hinge labels, 0 mountain and 1 valley')
    args = p.parse_args()
    if args.n < 1 or args.samples < 1:
        p.error('n and samples must be positive')
    if args.bits is not None and (len(args.bits) != 5*args.n-3 or set(args.bits) - {'0','1'}):
        p.error('expected 5n-3 labels, each 0 or 1')
    rng = random.Random(0)
    for i in range(args.samples):
        bits = args.bits or locally_valid(args.n, rng)
        arcs, pairs = problem(args.n, bits)
        reach = close(args.n, arcs, pairs) if maekawa(args.n, bits) else None
        survived = reach is not None
        result = witness(args.n, arcs, pairs, reach)
        if args.bits or (survived and result is None):
            print(args.n, bits, 'closure survives:', survived,
                  'witness:', result)
            break
    else:
        print(f'No false positive in {args.samples} sampled patterns.')
