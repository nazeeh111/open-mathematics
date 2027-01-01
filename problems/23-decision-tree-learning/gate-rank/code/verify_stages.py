"""Count leaf occurrences and audit the new learner on every word."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import islice

import stages
from trees import demand
from verify import functions, minimum
from verify_guards import audit
from verify_pair_votes import emit


def tables(n, start, stop):
    summary = Counter()
    for j, value in enumerate(islice(functions(n), start, stop), start):
        table = tuple(value >> x & 1 for x in range(1 << n))
        size, rank = minimum(table)
        for eps in (Fraction(1, 2 << n), Fraction(1, 8)):
            calls = 0

            def query(x):
                nonlocal calls
                demand(0 <= x < 1 << n, 'outside cube')
                calls += 1
                return table[x]

            info = {}
            try:
                tree = stages.learn(n, size, eps, query, info)
                demand(calls == info['queries'], 'query count')
                demand(info.get('certificate', 0) <= rank, 'invalid rank witness')
                errors = audit(tree, n, table.__getitem__, info, eps)
            except Exception as e:
                raise ValueError((n, j, value, str(eps))) from e
            summary.update(trees=1, calls=calls, words=1 << n, errors=errors,
                           leaves=info['leaves'], games=info.get('games', 0),
                           fallback=info.get('fallbacks', 0),
                           phases=info.get('stage_trials', 0),
                           states=info.get('stage_states', 0))
        summary['functions'] += 1
    emit(n=n, start=start, **summary)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('tables',))
    parser.add_argument('--dimension', type=int, choices=range(6))
    parser.add_argument('--stop', type=int)
    parser.add_argument('--start', type=int, default=0)
    args = parser.parse_args()
    if args.mode == 'tables':
        for dimension in (range(6) if args.dimension is None else [args.dimension]):
            tables(dimension, args.start, args.stop)
