"""Independent finite checks of gate, graph, moments and emitted histories."""
from fractions import Fraction
from functools import cache
from json import dumps
from math import ceil

from interaction import adjacency, enumerate_sets, learn
from shadow import recover, subsets
from trees import bits, demand, leaves, predict, summary
from verify_shadow import crossing, force_all


def limits():
    def stability(u):
        return (65*u+30*u**2+20*u**3+10*u**4+3*u**5)/128
    u = Fraction(39, 40)
    grid = 10**6
    sequence = [int(u*grid)]
    for _ in range(13):
        value = ceil(grid*stability(u))
        sequence.append(value)
        u = Fraction(value, grid)
    demand(u <= Fraction(1, 100) and sequence[-1] == 6949, 'contraction')
    print(dumps(dict(case='iteration', millionths=sequence), sort_keys=True), flush=True)


def raw_graph(t):
    m = len(t)-1
    return {i: sum(j for j in bits(m ^ i)
                   if any(t[z]+t[z | i | j] != t[z | i]+t[z | j]
                          for z in subsets(m ^ i ^ j))) for i in bits(m)}


def raw_alpha(graph, mask):
    return max(u.bit_count() for u in subsets(mask)
               if all(not u & graph[i] for i in bits(u)))


def literal_optima(t, family):
    """Min depths and leaf counts, min error and max expected squared posterior.

    Only the last two allow errors. Use uniform expectations even for
    exponentially small terminal cells.
    """
    full = len(t)-1

    @cache
    def compute(z, o):
        m = z | o
        free = m ^ full
        if not t[o | free] or t[o]:
            return (0, 1, Fraction(0), Fraction(1))
        mean = Fraction(sum(t[o | u] for u in subsets(free)), 1 << free.bit_count())
        depth, count, err, moment = 100, 1000000, min(mean, 1-mean), (2*mean-1)**2
        for i in bits(free):
            if m | i not in family:
                continue
            d, a, e, p = compute(z | i, o)
            h, b, f, q = compute(z, o | i)
            depth, count = min(depth, 1+max(d, h)), min(count, a+b)
            err, moment = min(err, (e+f)/2), max(moment, (p+q)/2)
        return depth, count, err, moment

    return compute(0, 0)


def gate():
    table = tuple(map(crossing, range(1024)))
    demand(sum(table) == 512, 'balance')
    for x, b in enumerate(table):
        demand(all(b <= table[x | i] for i in bits(1023)), 'monotonicity')
        for j in range(5):
            pair = 1 << j
            other = 31 ^ pair
            a = (1 << ((j-1) % 5)) | (1 << ((j+1) % 5))
            if x & other == a:
                demand(b == int(bool(x & (pair << 5))), 'data context')
            if x & other == other ^ a:
                demand(b == int(bool(x & pair)), 'control context')
    # Unnormalized transform of the sign target via butterfly operations.
    w = [2*b-1 for b in table]
    for i in bits(1023):
        for x in range(1024):
            if not x & i:
                w[x], w[x | i] = w[x]+w[x | i], w[x]-w[x | i]
    coeff = [Fraction(sum(v*v for x, v in enumerate(w) if x.bit_count() == j), 1024**2)
             for j in range(11)]
    demand([128*x for x in coeff] == [0, 65, 30, 20, 10, 3]+[0]*5, 'spectrum')
    p, shadow = recover(10, table.__getitem__)
    g = raw_graph(table)
    demand(g == adjacency(10, p), 'wrong neighborhoods')
    for i in bits(31):
        demand(g[i] == (31 ^ i)*33 and g[i << 5] == 31 ^ i, 'graph structure')
    alpha = [raw_alpha(g, m) for m in range(1024)]
    # A clique is an immediate upper bound on which tests can be unavoidable.
    # Compute the exact criterion independently on every clique.
    family = {m for m, a in enumerate(alpha) if a <= 1}
    unavoidable = {m for m in family if force_all(table, m, 10)}
    demand(unavoidable == family == shadow, 'gate families')
    maxima = sorted(m for m in family if all(m | i not in family for i in bits(1023 ^ m)))
    demand(maxima == [31, 62, 93, 155, 279, 527], 'maxima')
    print(dumps(dict(case='gate', inputs=1024, edges=sum(a.bit_count() for a in g.values())//2,
                     maxima=maxima, spectrum128=[int(128*v) for v in coeff]), sort_keys=True))
    for k in (1, 2):
        permitted = enumerate_sets(g, k)
        demand(permitted == {m for m in range(1024) if alpha[m] <= k}, 'independence sets')
        amount = sum(1 << m.bit_count() for m in permitted)
        opt = literal_optima(table, permitted)
        expected = ((100, 1000000, Fraction(1, 32), Fraction(15, 16)) if k == 1 else
                    (6, 22, Fraction(0), Fraction(1)))
        demand(opt == expected, 'unrestricted precision reference')
        print(dumps(dict(case='cap', k=k, masks=len(permitted), assignments=amount,
                         depth=opt[0] if k > 1 else None, leaves=opt[1] if k > 1 else None,
                         error=str(opt[2]), moment=str(opt[3])), sort_keys=True), flush=True)
    for mode in (False, True):
        r = {}
        t = learn(10, 22, table.__getitem__, replace=mode, stats=r)
        demand(t is not None and summary(t) == (22, 6), 'incorrect output')
        demand(all(predict(t, x) == b for x, b in enumerate(table)), 'prediction error')
        peak = max(alpha[mask] for mask, _, _ in leaves(t))
        demand(r['cap'] == 2-int(mode) and peak == 2, 'actual versus represented paths')
        print(dumps(dict(case='fit', replacement=mode, actual=peak, **r), sort_keys=True),
              flush=True)


if __name__ == '__main__':
    gate()
    limits()
