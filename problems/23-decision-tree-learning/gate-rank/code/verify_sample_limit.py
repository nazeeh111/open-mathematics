"""The fixed-query learner must reject unrepresentable lists before construction."""
from fractions import Fraction
from json import dumps
from sys import maxsize
from unittest.mock import patch

import frequent
from trees import demand


def forbidden(*_args):
    raise AssertionError('sample construction or membership call before length check')


def main():
    n = max(63, maxsize.bit_length())
    method, limit = frequent.sample_bound(n, 12, Fraction(1, 2))
    demand(method == 'tables' and limit > maxsize, 'example no longer tests the limit')
    with patch.object(frequent, 'bias_words', forbidden):
        try:
            frequent.learn(n, 12, Fraction(1, 2), forbidden)
        except OverflowError as exc:
            demand("container length" in str(exc) and "sample_bound" in str(exc), str(exc))
        else:
            raise AssertionError('missing container check')
    print(dumps(dict(method=method, rejected=True, queries=0, lists=0), sort_keys=True))


if __name__ == '__main__':
    main()
