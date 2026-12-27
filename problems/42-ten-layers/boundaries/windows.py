"""A two-layer formula using 3n-4 variables. Each word contributes unary and binary clauses."""
import argparse
from pathlib import Path
import sys

from conditions import digit
from tails import chain, check, image, ports, read, run


def clauses(n, words):
    """Return signed clauses. F and T are indexed by boundary, R by interior wire."""
    out = {(-k, -(k+1)) for k in range(1, n-1)}
    for x in words:
        k = n-x.bit_count()
        if k in (0, n):
            continue
        for i in ports(x ^ chain(n, k)):
            if not k-2 <= i <= k+1:
                out.add((k,))
                continue
            if 0 < i < n-1:
                role = 2*(n-1)+i
                out.add((k, role if i < k else -role))
            if i == k-2:
                out.add((k, k-1))
            if i == k+1:
                out.add((k, k+1))
        choice = n-1+k
        for a in (0, 1):
            left = digit(n, x, k-1-a)
            for mode in (0, 1):
                if left == digit(n, x, k+(a ^ mode)):
                    out.add((k, choice if mode == 0 else -choice))
    return sorted(out)


def given(n, formula, final):
    """Fix the set of final comparisons. The remaining clauses are units."""
    units = set()
    for row in formula:
        rest = []
        for x in row:
            if abs(x) >= n:
                rest.append(x)
            elif (abs(x) in final) == (x > 0):
                break
        else:
            if not rest:
                return None
            check(len(rest) == 1, "non-unit remainder")
            if -rest[0] in units:
                return None
            units.add(rest[0])
    return units


def recover(n, words, final, units):
    """Complete a model using active complementary pairs only."""
    first = set()
    for w in words:
        k = n-w.bit_count()
        if k not in final:
            mode = int(n-1+k in units)
            for a in (0, 1):
                i, j = k-1-a, k+(a ^ mode)
                if digit(n, w, i):
                    check(0 <= i < j < n and not digit(n, w, j), "wrong orientation")
                    first.add((i, j))
    last = [(k-1, k) for k in sorted(final)]
    for row in (first, last):
        check(len({i for e in row for i in e}) == 2*len(row), "overlap")
    for w in words:
        check(run(run(w, first), last) == chain(n, n-w.bit_count()), "wrong finish")
    return sorted(first), last


def emit(n, words, out):
    table = clauses(n, words)
    for k in range(1, n):
        print("c", k, "F", k, file=out)
        print("c", n-1+k, "T", k, file=out)
    for i in range(1, n-1):
        print("c", 2*(n-1)+i, "R", i+1, file=out)
    print("p cnf", 3*n-4, len(table), file=out)
    for row in table:
        print(*row, 0, file=out)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("width", type=int)
    cli.add_argument("prefix", type=Path)
    args = cli.parse_args()
    emit(args.width, image(args.width, read(args.prefix, args.width)), sys.stdout)
