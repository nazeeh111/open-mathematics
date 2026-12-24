"""Two exact six-bit counterexamples to using just the extremal-point count."""
from json import dumps
from trees import bits, demand
from verify import minimum
from verify_ranks import split
from verify_gates import direct_primes


def cost(v):
    return sum(len(direct_primes(v, b)) for b in (0, 1)), minimum(v)[0]


def case(v, tight):
    t = tuple(v >> x & 1 for x in range(64))
    for x in range(64):
        demand(all(t[x] >= t[x ^ i] for i in bits(x)), 'monotonicity')
    h, opt = cost(t)
    by_root = []
    for j in range(6):
        a, b = split(t, j)
        demand(a != b, 'inessential test')
        ha, la = cost(a)
        hb, lb = cost(b)
        by_root.append((ha+hb-h, la+lb))
    best = min(e for e, _ in by_root)
    relevant = [L for e, L in by_root if e == best]
    if tight:
        demand(best == 0 and opt == h and max(relevant) > opt, 'tie counterexample')
    else:
        demand(min(relevant) > opt, 'strict counterexample')
    print(dumps(dict(positive=sorted(direct_primes(t, 1)), table=str(v), H=h,
                     optimum=opt, excess_and_size=by_root), sort_keys=True))


if __name__ == '__main__':
    case(18373784884163379200, True)
    case(18225197432675762176, False)
