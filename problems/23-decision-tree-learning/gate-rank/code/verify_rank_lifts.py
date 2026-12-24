"""Exercise the low-rank fallback, full-cube predictions and sparse counterexamples."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from json import dumps

from rank_lifts import automatic, learn, search_sign
from trees import demand, leaves, predict, summary
from verify import functions, minimum
from verify_gates import direct_primes


def case(n, v, out):
    t = tuple(v >> x & 1 for x in range(1 << n))
    s = minimum(t)[0]
    h = sum(len(direct_primes(t, b)) for b in (0, 1))
    a = s-h
    demand(a >= 0, 'lower bound')
    st = {}
    u = learn(n, s, Fraction(1, 8), t.__getitem__, exceptions=a, stats=st)
    demand(u is not None, 'missed comparator')
    size, depth = summary(u)
    demand(all(predict(u, x) == b for x, b in enumerate(t)), 'full-depth semantics')
    demand(st['expanded'] == size and st['upper'] <= s and depth <= n, 'occurrences')
    demand(a or size <= s, 'strongly proper when tight')
    out.update(dict(tables=1, assignments=len(t), tight=int(not a)))
    for name in ('repairs', 'subset_hits', 'separations', 'searches', 'added', 'fallbacks'):
        out[name] += st.get(name, 0)
    out['max_states'] = max(out['max_states'], st['states'])
    out['max_leaves'] = max(out['max_leaves'], size)
    if n <= 4 or n == 6:
        st = {}
        tree = automatic(n, s, Fraction(1, 8), t.__getitem__, stats=st)
        demand(st['budget'] <= 2*a, 'trial count')
        demand(all(predict(tree, x) == b for x, b in enumerate(t)), 'automatic accuracy')
        summary(tree)


def extra():
    for v in (4243122176, 18373784884163379200, 18225197432675762176):
        n = (v.bit_length()-1).bit_length()
        out = Counter(n=n)
        case(n, v, out)
        print(dumps(dict(table=str(v), **out), sort_keys=True), flush=True)


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--dimension', type=int, choices=range(6))
    p.add_argument('--start', type=int, default=0)
    p.add_argument('--stop', type=int)
    p.add_argument('--extra', action='store_true')
    args = p.parse_args()
    if args.extra:
        extra()
    else:
        for n in range(6) if args.dimension is None else [args.dimension]:
            out = Counter(n=n)
            for ix, v in enumerate(functions(n)):
                if ix < args.start:
                    continue
                if args.stop is not None and ix >= args.stop:
                    break
                try:
                    case(n, v, out)
                except Exception as e:
                    raise ValueError((n, ix, v)) from e
            print(dumps(out, sort_keys=True), flush=True)
