"""Universally foldable column-orientation profiles in a three-row grid."""

import argparse
import subprocess
import tempfile
from itertools import pairwise, product
from pathlib import Path

from strip_join import hinges
from succinct import lower_is_first


def encode(profile, middle):
    n = len(profile)
    if not n or len(middle) != n - 1:
        raise ValueError("expected n column orientations and n-1 middle-row directions")
    bits = []
    for a, _, page in hinges(3, n):
        row, col = divmod(a, n)
        if page >= 2:
            forward = profile[col]
        else:
            forward = middle[col] ^ (row != 1 and profile[col] == profile[col + 1])
        bits.append(str(int(not forward) ^ ((row + col) % 2)))
    return "".join(bits)


def changes(profile):
    return [i for i, (a, b) in enumerate(pairwise(profile)) if a != b]


def obstruction(profile):
    """Return a locally valid failing direction sequence, or None for a universal profile."""
    cuts = changes(profile)
    for a, b in pairwise(cuts):
        if b > a + 1:
            length = b - a
            middle = [False] * (len(profile) - 1)
            core = [False] * (length - 1) + [True, bool(length % 2)]
            middle[a : b + 1] = [x ^ profile[a] for x in core]
            return tuple(middle)
    return None


def stamp(cols, arrow):
    # Insert each new cell next to its predecessor. The predecessor then
    # remains on the chosen side of all subsequent cells.
    low, high = [], []
    for a, b in pairwise(cols):
        (low if arrow[min(a, b)] == (a < b) else high).append(a)
    return low + [cols[-1]] + high[::-1]


def end_packet(n, cols, profile, outer):
    path = stamp(cols, outer)
    rows = (0, 1, 2) if profile[cols[0]] else (2, 1, 0)
    return [r * n + c for r in rows for c in (reversed(path) if r == 1 else path)]


def universal_order(n, bits):
    """Given a locally valid MV grid, recognize universal profiles and return a stack."""
    profile = [lower_is_first(n, bits, 0, c, True) for c in range(n)]
    if any(lower_is_first(n, bits, 1, c, True) != s for c, s in enumerate(profile)):
        return None
    cuts = changes(profile)
    if cuts and cuts[-1] - cuts[0] + 1 != len(cuts):
        return None
    outer = [lower_is_first(n, bits, 0, c, False) for c in range(n - 1)]
    if not cuts:
        return tuple(end_packet(n, range(n), profile, outer))
    first, last = cuts[0], cuts[-1] + 1
    middle = [lower_is_first(n, bits, 1, c, False) for c in range(n - 1)]
    stack = []
    for c in stamp(range(first, last + 1), middle):
        if c == first:
            stack.extend(end_packet(n, range(c, -1, -1), profile, outer))
        elif c == last:
            stack.extend(end_packet(n, range(c, n), profile, outer))
        else:
            rows = (0, 1, 2) if profile[c] else (2, 1, 0)
            stack.extend(r * n + c for r in rows)
    return tuple(stack)


def check(solver, checker):
    from asymmetric_capped import OrderCNF, run_solver
    from closure import maekawa, problem
    from longitudinal_code import directed_hinges, valid_order

    for n in range(1, 7):
        count = 0
        for profile in product((False, True), repeat=n):
            if obstruction(profile) is not None:
                continue
            for mid in product((False, True), repeat=n - 1):
                labels = encode(profile, mid)
                stack = universal_order(n, labels)
                assert maekawa(n, labels) and sorted(stack) == list(range(3 * n))
                assert valid_order(stack, directed_hinges(n, labels))
                count += 1
        print(f"Width {n}: checked {count} full folding orders.", flush=True)
    scratch = Path(__file__).resolve().parent / "lean/.build"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch) as directory:
        cnf = Path(directory) / "obstruction.cnf"
        proof = Path(directory) / "obstruction.lrat"
        for length in range(2, 14):
            s = (False,) + (True,) * length + (False,)
            labels = encode(s, obstruction(s))
            n = length + 2
            assert maekawa(n, labels)
            OrderCNF(n, problem(n, labels)[0]).write(cnf, [])
            proof.unlink(missing_ok=True)
            run_solver(solver, cnf, 20, proof)
            subprocess.run([checker, cnf, proof], check=True)
            print(f"Internal run {length}: exclusion verified.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", nargs="?", help="one bit per column (1 means A<B<C)")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--solver")
    parser.add_argument("--lrat-checker")
    args = parser.parse_args()
    if args.check and args.solver and args.lrat_checker:
        check(args.solver, args.lrat_checker)
    elif args.profile and not args.check and set(args.profile) <= set("01"):
        profile = tuple(c == "1" for c in args.profile)
        mid = obstruction(profile)
        print(
            "every locally valid completion folds"
            if mid is None
            else f"unfoldable completion: {encode(profile, mid)}"
        )
    else:
        parser.error(
            "provide a profile or use --check --solver PATH --lrat-checker PATH"
        )
