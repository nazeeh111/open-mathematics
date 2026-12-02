"""Recognize and construct the three-row flat folds in the isolated-pin family."""

import argparse
import tempfile
from itertools import pairwise, product
from pathlib import Path

from asymmetric_capped import OrderCNF, run_solver
from closure import maekawa, problem
from strip_join import hinges


def isolated(word):
    return (
        bool(word)
        and not (set(word) - set("0AC"))
        and all(a == "0" or b == "0" for a, b in pairwise(word))
    )


def labels(word):
    if not isolated(word):
        raise ValueError("use 0, A, C with at least one column and no consecutive pins")
    n = len(word)
    bits = []
    for a, b, page in hinges(3, n):
        r, c = divmod(a, n)
        if page < 2:
            pin = word[c] if word[c] != "0" else word[c + 1]
            flipped = (pin == "A" and r != 0) or (pin == "C" and r != 2)
            forward = (c % 2 == 0) != flipped
        else:
            pin = word[c]
            flipped = (pin == "A" and r == 0) or (pin == "C" and r == 1)
            forward = ((r + c) % 2 == 0) != flipped
        bits.append(str(int(not forward) ^ ((r + c) % 2)))
    return "".join(bits)


def decode(n, bits):
    """Return the candidate word only if every physical label agrees."""
    if n < 1 or len(bits) != 5 * n - 3 or set(bits) - set("01"):
        return None
    marks = {(a, b): bit for (a, b, _), bit in zip(hinges(3, n), bits)}
    alphabet = {"00": "0", "10": "A", "01": "C"}
    word = []
    for c in range(n):
        mark = alphabet.get(marks[c, c + n] + marks[c + n, c + 2 * n])
        if mark is None:
            return None
        word.append(mark)
    word = "".join(word)
    return word if isolated(word) and labels(word) == bits else None


def folds(word):
    if "A" in word and "C" in word:
        return False
    cuts = [i for i in range(len(word) - 1) if word[i : i + 2] == "00"]
    return not cuts or cuts[-1] - cuts[0] + 1 == len(cuts)


def packet(word, columns, first_on_left):
    # Within an alternating packet the same upper-strip row is always lower.
    n = len(word)
    c = columns.start
    bottom = 0 if ((c % 2 == 0) != (word[c] != "0")) else 1
    first = [j for j in columns if j % 2 == bottom]
    other = [j for j in columns if j % 2 != bottom]
    order = first + other[::-1] if first_on_left else first[::-1] + other
    return [bottom * n + j for j in order] + [
        (1 - bottom) * n + j for j in reversed(order)
    ]


def witness(word):
    if not isolated(word):
        raise ValueError("word is outside the isolated-pin family")
    if not folds(word):
        return None
    n = len(word)
    left, right = word.find("00"), word.rfind("00") + 1
    if left < 0:
        upper = packet(word, range(n), True)
    else:
        blocks = {
            c: [n + c, c] if c % 2 else [c, n + c] for c in range(left + 1, right)
        }
        blocks[left] = packet(word, range(left + 1), False)
        blocks[right] = packet(word, range(right, n), True)
        indices = [c for c in range(0, n, 2) if c in blocks]
        indices.extend(c for c in reversed(range(1, n, 2)) if c in blocks)
        upper = [v for c in indices for v in blocks[c]]
    stack = []
    for v in upper:
        if v < n:
            stack.append(v)
        elif (v - n) % 2:
            stack.extend((v, v + n))
        else:
            stack.extend((v + n, v))
    if "C" in word:
        stack = [(2 - v // n) * n + v % n for v in stack]
    return stack


def check_stack(n, bits, stack, omit=None):
    retained = [v for v in stack if v % n != omit]
    rank = {v: i for i, v in enumerate(retained)}
    assert len(rank) == len(retained)
    assert sorted(rank) == [v for v in range(3 * n) if v % n != omit]
    edges, pairs = problem(n, bits)
    for a, b, _ in edges:
        if a in rank and b in rank:
            assert rank[a] < rank[b]
    for a, b, c, d in pairs:
        if all(v in rank for v in (a, b, c, d)):
            assert not (
                rank[a] < rank[c] < rank[b] < rank[d]
                or rank[c] < rank[a] < rank[d] < rank[b]
            )


def strip_witnesses(n):
    """Orders for the two overlapping strips of the left-A/right-C obstruction."""
    last = n - 1
    columns = list(range(2, last, 2)) + list(reversed(range(1, last, 2)))
    result = []
    for row in (0, 2):
        order = []
        for col in columns:
            b, outer = n + col, row * n + col
            if col in (1, last - 1):
                end = 0 if col == 1 else last
                bend, oend = n + end, row * n + end
                pinned_here = (row == 0) == (end == 0)
                order.extend(
                    (b, bend, oend, outer) if pinned_here else (b, outer, oend, bend)
                )
            else:
                order.extend((b, outer) if col % 2 else (outer, b))
        result.append(order)
    return result


def check(solver=None):
    scratch = Path(__file__).resolve().parent / "lean/.build"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch) as tmp:
        for n in range(1, 10):
            accepted = count = 0
            for symbols in product("0AC", repeat=n):
                word = "".join(symbols)
                if not isolated(word):
                    continue
                count += 1
                bits = labels(word)
                assert decode(n, bits) == word and maekawa(n, bits)
                stack = witness(word)
                if stack is not None:
                    accepted += 1
                    check_stack(n, bits, stack)
                if solver and n <= 7:
                    encoding = OrderCNF(n, problem(n, bits)[0])
                    cnf = Path(tmp) / "input.cnf"
                    encoding.write(cnf, [])
                    run_solver(solver, cnf, 10 if stack is not None else 20)
            assert count == (2 ** (n + 2) - (-1) ** n) // 3
            print(f"Width {n}: {accepted} of {count} patterns fold.", flush=True)
    for n in range(5, 42, 2):
        word = "A" + "0" * (n - 2) + "C"
        bits = labels(word)
        check_stack(n, bits, witness("0" + word[1:]), omit=0)
        check_stack(n, bits, witness(word[:-1] + "0"), omit=n - 1)
        upper, lower = strip_witnesses(n)
        assert [v for v in upper if v // n == 1] == [v for v in lower if v // n == 1]
        edges, pairs = problem(n, bits)
        for outer, order in ((0, upper), (2, lower)):
            rank = {v: i for i, v in enumerate(order)}
            assert len(order) == len(rank)
            assert sorted(rank) == [v for v in range(3 * n) if v // n in (outer, 1)]
            assert all(
                rank[a] < rank[b] for a, b, _ in edges if a in rank and b in rank
            )
            assert all(
                not (
                    rank[a] < rank[c] < rank[b] < rank[d]
                    or rank[c] < rank[a] < rank[d] < rank[b]
                )
                for a, b, c, d in pairs
                if all(v in rank for v in (a, b, c, d))
            )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "word", nargs="?", help="one letter 0, A, or C per physical column"
    )
    parser.add_argument("--check", action="store_true")
    parser.add_argument(
        "--solver",
        help="also compare all inputs in this family through width seven with CaDiCaL",
    )
    parser.add_argument(
        "--labels",
        nargs=2,
        metavar=("WIDTH", "BITS"),
        help="classify a physical input if it is in this family",
    )
    args = parser.parse_args()
    if args.check:
        check(args.solver)
    elif args.labels:
        word = decode(int(args.labels[0]), args.labels[1])
        print(
            "outside this family"
            if word is None
            else "foldable"
            if folds(word)
            else "unfoldable"
        )
    elif args.word:
        print(len(args.word), labels(args.word))
        stack = witness(args.word)
        if stack is None:
            print("unfoldable")
        else:
            print("layer order:", *stack)
    else:
        parser.error("supply a word, --labels, or --check")
