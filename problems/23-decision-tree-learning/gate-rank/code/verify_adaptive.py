"""Run the unified entry point with only a dimension, a bound, a tolerance and an oracle."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from json import dumps
from random import Random

from adaptive import learn
from trees import bits, ceil_log, demand, predict, summary
from verify import functions, minimum
from verify_gates import direct_primes
from verify_optimum import optimum


def case(n, v, out):
    t = tuple(v >> x & 1 for x in range(1 << n))
    s = minimum(t)[0]
    H = sum(len(direct_primes(t, b)) for b in (0, 1))
    calls = set()
    def oracle(x):
        demand(0 <= x < len(t) and x not in calls, 'query range or duplicate')
        calls.add(x)
        return t[x]
    record = {}
    u = learn(n, s, Fraction(1, 4), oracle, stats=record)
    demand(len(calls) == record['queries'], 'missed query')
    size, depth = summary(u)
    demand([size, depth] == [record['leaves'], record['depth']], 'expansion')
    demand(all(predict(u, x) == b for x, b in enumerate(t)), 'incorrect leaf')
    bound = min(optimum(t)-1, ceil_log(s-H+1)**2)
    demand(record['exponent'] <= bound, 'incorrect trial exponent')
    out.update(dict(tables=1, assignments=len(t), queries=len(calls)))
    out[record['method']] += 1
    out['max_leaves'] = max(out['max_leaves'], size)
    out['max_exponent'] = max(out['max_exponent'], record['exponent'])


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--dimension', type=int, choices=range(6))
    p.add_argument('--start', type=int, default=0)
    p.add_argument('--stop', type=int)
    p.add_argument('--extra', action='store_true')
    args = p.parse_args()
    if args.extra:
        seed = 4365
        rnd = Random(seed)
        for n in (6, 7):
            out = Counter(n=n, seed=seed)
            for i in range(80):
                terms = [rnd.randint(1, (1 << n)-1) for _ in range(n+2)]
                v = sum(1 << x for x in range(1 << n) if any(x & m == m for m in terms))
                case(n, v, out)
            print(dumps(out, sort_keys=True), flush=True)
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
