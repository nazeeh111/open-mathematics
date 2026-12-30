"""Finite checks of the two structural comparisons in the paper."""
from itertools import combinations, product

from sandwich import missing_mix
from trees import bits, demand
from verify_gates import direct_primes
from verify_pair_votes import emit


def groups(v, m):
    h = 2*v+1
    n = h*2+1+2*m
    full = (1 << n)-1
    a = tuple(bits((1 << h)-1))
    b = tuple(i << h for i in a)
    z = 1 << (2*h)
    u = tuple(z << (j+1) for j in range(m))
    y = tuple(i << m for i in u)
    def label(x):
        gate = min((x & sum(a)).bit_count(), (x & sum(b)).bit_count())+bool(x & z) > v
        graph = bool((x & z and x & u[0]) or
                     any(x & i and (x & (sum(y) ^ j)) for i, j in zip(u,y)))
        return int(gate or graph)
    table = tuple(map(label, range(full+1)))
    primes = {i | j for i in u for j in y if u.index(i) != y.index(j)}
    primes.add(z | u[0])
    for control in (0, 1):
        size = v+1-control
        primes.update(sum(p)+sum(q)+control*z
                      for p, q in product(combinations(a, size), combinations(b, size)))
    demand(primes == direct_primes(table, 1), 'positive rows')
    tested = 0
    for area in range(1, full):
        if area.bit_count() < 2:
            continue
        # An active section of a module must give the same prime traces for
        # every complementary part. A missing combination refutes the module.
        demand(missing_mix(((), sorted(primes)), area) is not None, 'possible module')
        tested += 1
    emit(v=v, m=m, n=n, primes=len(primes), checked=tested, positive=sum(table))


def cap(b):
    # Use only the b indicated witnesses from the long OR in the proof.
    mask = (1 << b)-1
    positive = tuple((mask << (j*b)) | (1 << (b*b+j)) for j in range(b))
    negative = tuple(sum(1 << (j*b+i) for j in range(b)) for i in range(b))
    demand(all(not p & q for side in (positive, negative)
               for p,q in combinations(side, 2)), 'packing')
    law = [(p | q, p & q) for p,q in product(positive, negative)]
    demand(len(set(i for _, i in law)) == b*b and
           all(i.bit_count() == 1 for _, i in law), 'directions')
    peak = max(sum(bool(i & u) for u,_ in law) for i in bits((1 << (b*b+b))-1))
    demand(peak == 2*b-1, 'maximum incidence')
    emit(width=b, count=len(law), peak=peak)


if __name__ == '__main__':
    for v, m in ((1, 3), (2, 3), (1, 5)):
        groups(v, m)
    for b in (2, 3, 5, 10, 20):
        cap(b)
