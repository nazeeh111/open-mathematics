"""Test every increasing oracle on up to five bits at its exact leaf bound."""
from collections import Counter
from fractions import Fraction
import json

from learn import learn
from census import tables, costs
from trees import demand, predict, leaves


def audit(n):
    total = Counter()
    for table in tables(n):
        size, _ = costs(n, table)
        asked = set()

        def oracle(x):
            demand(0 <= x < 1 << n and x not in asked, 'invalid repeated query')
            asked.add(x)
            return table >> x & 1

        tree, log = learn(n, size, Fraction(1, 16), oracle)
        demand(log['queries'] == len(asked), 'incorrect training count')
        demand(all(predict(tree, x) == table >> x & 1 for x in range(1 << n)), 'error')
        demand(sum(1 for _ in leaves(tree)) == log['leaves'] >= size, 'size')
        total['tables'] += 1
        total['words'] += 1 << n
        for k in ('queries', 'leaves', 'accepted_wins', 'new_root', 'extras',
                  'schedule_states', 'gaps', 'dead_trials'):
            total[k] += log.get(k, 0)
    return dict(total, n=n)


if __name__ == '__main__':
    result = [audit(n) for n in range(6)]
    demand([r['tables'] for r in result] == [2, 3, 6, 20, 168, 7581], 'coverage')
    print(json.dumps(result, sort_keys=True, indent=2))
