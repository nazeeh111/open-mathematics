"""A long OR exercises branch depth without changing the recursion limit."""
from fractions import Fraction
from sys import getrecursionlimit
from groups import learn, predict


def main():
    limit = getrecursionlimit()
    for n, extra in [(12, 0), (1000, 0), (1100, 1)]:
        # The leaf bound n+1 comes from testing up to the first high bit.
        # At this tolerance every possible yes must be recognized by our scan.
        t = learn(n, 1, n + 1, 0, Fraction(1, 1 << (n+extra)), bool)
        assert t is not None
        seen, u = 0, t
        leaves = 1
        while isinstance(u, tuple):
            i, u, y = u
            assert i.bit_count() == 1 and not (i & seen) and y == 1
            seen |= i
            leaves += 1
        assert u == 0 and seen == (1 << n)-1 and leaves == n+1
        assert not predict(t, 0) and predict(t, 1 << (n-1))
        assert getrecursionlimit() == limit
        print("Verified full OR chain", n, "tests and", leaves, "leaves")


if __name__ == "__main__":
    main()
