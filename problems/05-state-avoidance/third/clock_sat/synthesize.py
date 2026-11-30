import argparse
from itertools import combinations
from math import lcm
import re
import subprocess


ANCHORS = range(4)
PAIRS = tuple(combinations(ANCHORS, 2))
SURVIVORS = ((0, 1), (0, 1, 2), (0, 1, 3), (0, 1, 2, 3))


def choice(terms):
    terms = sorted(set(terms))
    return "(or " + " ".join(terms) + ")" if terms else "false"


def conjunction(terms):
    return "(and " + " ".join(terms) + ")"


def smt_problem(lengths, threshold, require_connectivity=True, require_sync=True):
    periods = (1, *lengths)
    bound = threshold - 1
    width = max(1, (2 * bound).bit_length())

    def bits(value, size=2):
        return f"(_ bv{value} {size})"

    def at(anchor, time):
        if anchor == 0:
            return bits(1)
        return f"r{anchor}_{time % periods[anchor]}"

    def eq(expr, value):
        return f"(= {expr} {bits(value)})"

    def assert_(condition):
        lines.append(f"(assert {condition})")

    lines = ["(set-logic QF_BV)"]
    rows = [at(a, t) for a in (1, 2, 3) for t in range(periods[a])]
    lines.extend(f"(declare-const {row} (_ BitVec 2))" for row in rows)

    for i in range(4):
        lines.append(f"(declare-const d{i} (_ BitVec {width}))")
        assert_(f"(bvule d{i} {bits(bound, width)})")

    if require_connectivity:
        for size in (1, 2, 3):
            for sources in combinations(ANCHORS, size):
                cross = (
                    eq(at(a, t), b)
                    for a in sources
                    for b in ANCHORS
                    if b not in sources
                    for t in range(periods[a])
                )
                assert_(choice(cross))

    # A rotation before the first a leaves the initial set unchanged.
    # With connectivity the first image contains all four anchors.
    first = {a: choice(eq(row, a) for row in rows) for a in (0, 2, 3)}
    assert_(first[0])
    if require_connectivity:
        assert_(f"(= d3 {bits(bound, width)})")
    else:
        for i, pattern in enumerate(SURVIVORS):
            conditions = [
                first[a] if a in pattern else f"(not {first[a]})" for a in (2, 3)
            ]
            assert_(f"(=> {conjunction(conditions)} (= d{i} {bits(bound, width)}))")

    # Macro costs greater than or equal to bound impose no restriction.
    for time in range(bound - 1):
        cost = bits(time + 1, width)
        for s, source in enumerate(SURVIVORS):
            for a in (0, 2, 3):
                found = choice(eq(at(x, time), a) for x in source)
                lines.append(f"(define-fun m{s}_{time}_{a} () Bool {found})")
            live = f"m{s}_{time}_0"
            assert_(f"(=> (not {live}) (bvule d{s} {cost}))")
            for i, target in enumerate(SURVIVORS):
                conditions = [
                    f"m{s}_{time}_{a}" if a in target else f"(not m{s}_{time}_{a})"
                    for a in (2, 3)
                ]
                assert_(
                    f"(=> {conjunction([live, *conditions])} "
                    f"(bvule d{s} (bvadd {cost} d{i})))"
                )

    if require_sync:
        # A pair merges or moves to one of lower positive rank.
        for i in range(len(PAIRS)):
            lines.append(f"(declare-const s{i} (_ BitVec 3))")
            assert_(f"(bvuge s{i} #b001)")
            assert_(f"(bvule s{i} #b110)")
        for i, (a, b) in enumerate(PAIRS):
            phases = [
                (at(a, t), at(b, t)) for t in range(lcm(periods[a], periods[b]))
            ]
            witnesses = [f"(= {x} {y})" for x, y in phases]
            for j, (c, d) in enumerate(PAIRS):
                if i == j:
                    continue
                edges = choice(
                    conjunction([eq(x, u), eq(y, v)])
                    for x, y in phases
                    for u, v in ((c, d), (d, c))
                )
                witnesses.append(f"(and (bvult s{j} s{i}) {edges})")
            assert_(choice(witnesses))

    return "\n".join(lines) + "\n", rows


def solve(problem, rows, z3, timeout):
    command = [z3, "-in", "-smt2", f"-T:{timeout}"]
    with subprocess.Popen(
        command, text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE
    ) as process:
        process.stdin.write(problem + "(check-sat)\n")
        process.stdin.flush()
        status = process.stdout.readline().strip()
        if status == "sat":
            process.stdin.write("(get-value (" + " ".join(rows) + "))\n")
            process.stdin.flush()
        process.stdin.close()
        model = process.stdout.read()
        exit_code = process.wait()
    if status not in {"sat", "unsat", "unknown", "timeout"} or exit_code not in (0, 101):
        raise RuntimeError(f"solver failed with code {exit_code}: {status}\n{model}")
    values = re.findall(r"\((r\d_\d+) #b([01]{2})\)", model)
    if status == "sat" and [name for name, _ in values] != rows:
        raise RuntimeError(f"unexpected model: {model}")
    return status, [int(value, 2) for _, value in values]


def main():
    parser = argparse.ArgumentParser(description="Exact periodic register synthesis")
    parser.add_argument("periods", type=int, nargs=3, metavar="PERIOD")
    parser.add_argument("--threshold", type=int, help="minimum avoidance length")
    parser.add_argument("--z3", default="z3", help="path to Z3")
    parser.add_argument("--timeout", type=int, default=30, help="solver seconds")
    parser.add_argument("--emit", action="store_true", help="print the SMT-LIB instance")
    parser.add_argument("--allow-disconnected", action="store_true")
    parser.add_argument("--allow-unsynchronizing", action="store_true")
    args = parser.parse_args()
    if min(args.periods) < 1 or args.threshold is not None and args.threshold < 2:
        parser.error("periods must be positive and the threshold at least two")
    threshold = args.threshold or 2 * sum(args.periods) + 1
    problem, rows = smt_problem(
        args.periods, threshold, not args.allow_disconnected,
        not args.allow_unsynchronizing,
    )
    if args.emit:
        print(problem + "(check-sat)")
    else:
        status, values = solve(problem, rows, args.z3, args.timeout)
        prefix = " ".join(map(str, args.periods))
        table = "".join(str(x) for x in values)
        print(f"{prefix} threshold={threshold} {status}" + (f" {table}" if table else ""))


if __name__ == "__main__":
    main()
