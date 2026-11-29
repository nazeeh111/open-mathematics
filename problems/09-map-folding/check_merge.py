"""Compare the polynomial merge with independent complete-stack enumeration."""
from collections import Counter, defaultdict
from itertools import product
from forced_strips import merge, recognize
from strip_join import orders, hinges


def projections(n, order):
    return tuple(v for v in order if v < 2*n), tuple(v for v in order if v >= n)


def labels(n, order):
    rank = {v:i for i,v in enumerate(order)}
    return ''.join(str(int((rank[a] > rank[b]) ^ (sum(divmod(a,n)) % 2)))
                   for a,b,_ in hinges(3,n))


def locally_admissible(n):
    edges = list(hinges(3,n))
    free = [(a,b) for a,b,_ in edges if a//n == 0 or b == a+n]
    for bits in product((0,1),repeat=len(free)):
        data = dict(zip(free,bits))
        for r in range(2):
            for c in range(n-1):
                a = r*n+c
                data[a+n,a+n+1] = 1 ^ data[a,a+1] ^ data[a,a+n] ^ data[a+1,a+1+n]
        yield ''.join(str(data[a,b]) for a,b,_ in edges)


def consecutive(n, order):
    previous = [None,None]
    for v in order:
        if n <= v < 2*n:
            previous = [None,None]
        else:
            k = int(v >= 2*n)
            if previous[k] is not None and abs(previous[k]-v) != 1:
                return False
            previous[k] = v
    return True


def check(n):
    full = set(orders(3,n))
    projected = {projections(n,o) for o in full}
    possible = {labels(n,o) for o in full}
    consecutive_labels = {labels(n,o) for o in full if consecutive(n,o)}
    top, bottom = defaultdict(list), defaultdict(list)
    for o in orders(2,n):
        top[tuple(v for v in o if v>=n)].append(o)
        bottom[tuple(v+n for v in o if v<n)].append(tuple(v+n for v in o))
    pairs = Counter()
    for m in top:
        for u,d in product(top[m],bottom[m]):
            if not consecutive(n,u) or not consecutive(n,d):
                continue
            result = merge(n,u,d)
            actual = (u,d) in projected
            assert (result is not None) == actual
            if result is not None:
                assert tuple(result) in full and projections(n,result)==(u,d)
            pairs[actual] += 1
    outcomes = Counter()
    for bits in locally_admissible(n):
        status, result = recognize(n,bits)
        outcomes[status] += 1
        if status != 'outside':
            assert (status=='yes') == (bits in possible)
            if status=='yes':
                assert tuple(result) in full and labels(n,result)==bits
    print(f'n={n} eligible pairs yes/no: {pairs[True]}/{pairs[False]}; '
          f'forced-strip labels yes/no: {outcomes["yes"]}/{outcomes["no"]}; '
          f'feasible labels with no consecutive-run witness: {len(possible-consecutive_labels)}')


if __name__ == '__main__':
    import sys
    for n in map(int,sys.argv[1:] or (1,2,3,4)):
        check(n)
