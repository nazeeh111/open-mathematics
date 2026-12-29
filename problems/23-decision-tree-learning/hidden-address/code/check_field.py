"""Exercise the field branch inside the nested learner on a real oracle."""
from unittest.mock import patch
import json
import nested


def field_trial():
    n, budget = 19, 1
    bit = 1 << (n-1)
    assert n > 8 * budget + 2 * n.bit_length()
    observed = set()

    def query(x):
        assert 0 <= x < 1 << n
        observed.add(x)
        return bool(x & bit)

    report = {}
    with patch.object(nested, 'power_words', wraps=nested.power_words) as generator:
        tree = nested.nested(n, budget, query, report)
        generator.assert_called_once_with(n, 4 * budget)
    assert tree == (bit, False, True)
    assert report["queries"] == len(observed)
    assert nested.certified(tree, query, (1 << n)-1, budget)
    return dict(n=n, budget=budget, tested_bit=tree[0].bit_length(),
                low=tree[1], high=tree[2], field_invocations=1, **report)


if __name__ == "__main__":
    print(json.dumps(field_trial(), sort_keys=True, indent=2))
