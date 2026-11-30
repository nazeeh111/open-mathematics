import argparse
from itertools import combinations
import re
import subprocess


ANCHORS = range(4)
PAIRS = tuple(combinations(ANCHORS, 2))
MASKS = ((0, 1), (0, 1, 2), (0, 1, 3), (0, 1, 2, 3))


def any_of(terms):
    terms = tuple(dict.fromkeys(terms))
    return "(or " + " ".join(terms) + ")" if terms else "false"


def all_of(terms):
    return "(and " + " ".join(terms) + ")"


def build_problem(period, threshold, fixed=None, rows_fixed=None, sync=True):
    bits = lambda value, width=2: f"(_ bv{value} {width})"
    offset_width = period.bit_length()
    bound = threshold - 1
    distance_width = max(1, (bound + period).bit_length())
    lines = ["(set-logic QF_BV)"]
    rows = [f"r_{t}" for t in range(period)]

    def declare(name, width):
        lines.append(f"(declare-const {name} (_ BitVec {width}))")

    def assert_(condition):
        lines.append(f"(assert {condition})")

    def eq(expr, value):
        return f"(= {expr} {bits(value)})"

    def rotate(offset):
        row = rows
        for j in range(offset_width):
            next_row = [f"{offset}_{j}_{t}" for t in range(period)]
            bit = f"(= ((_ extract {j} {j}) {offset}) #b1)"
            for t, name in enumerate(next_row):
                rotate_by = (t + (1 << j)) % period
                cond = f"(ite {bit} {row[rotate_by]} {row[t]})"
                lines.append(f"(define-fun {name} () (_ BitVec 2) {cond})")
            row = next_row
        return row

    for row in rows:
        declare(row, 2)
    if rows_fixed is not None:
        for row, value in zip(rows, rows_fixed, strict=True):
            assert_(eq(row, value))

    query = [*rows]
    if fixed is None:
        for name in ("x", "y"):
            declare(name, offset_width)
            query.append(name)
        assert_(f"(bvult {bits(0, offset_width)} x)")
        assert_("(bvult x y)")
        assert_(f"(bvult y {bits(period, offset_width)})")
        xrow, yrow = rotate("x"), rotate("y")
    else:
        x, y = fixed
        xrow = [rows[(t + x) % period] for t in range(period)]
        yrow = [rows[(t + y) % period] for t in range(period)]
    outputs = ([bits(1)] * period, rows, xrow, yrow)

    # Presence of q suffices for connectivity. Other symbols ensure actual
    # rank four, since the initial gate image is all four anchors.
    for value in (0, 2, 3):
        assert_(any_of(eq(row, value) for row in rows))

    for i in range(4):
        declare(f"d{i}", distance_width)
        assert_(f"(bvule d{i} {bits(bound, distance_width)})")
    assert_(f"(= d3 {bits(bound, distance_width)})")

    for t in range(min(period, bound - 1)):
        cost = bits(t + 1, distance_width)
        for i, source in enumerate(MASKS):
            for value in (0, 2, 3):
                present = any_of(eq(outputs[anchor][t], value) for anchor in source)
                lines.append(f"(define-fun m{i}_{t}_{value} () Bool {present})")
            live = f"m{i}_{t}_0"
            assert_(f"(=> (not {live}) (bvule d{i} {cost}))")
            for j, dest in enumerate(MASKS):
                pattern = [
                    f"m{i}_{t}_{a}" if a in dest else f"(not m{i}_{t}_{a})"
                    for a in (2, 3)
                ]
                condition = all_of([live, *pattern])
                assert_(f"(=> {condition} (bvule d{i} (bvadd {cost} d{j})))")

    if sync:
        for i in range(len(PAIRS)):
            declare(f"s{i}", 3)
            assert_(f"(bvuge s{i} #b001)")
            assert_(f"(bvule s{i} #b110)")
        for i, (a, b) in enumerate(PAIRS):
            values = tuple(zip(outputs[a], outputs[b], strict=True))
            witnesses = [f"(= {left} {right})" for left, right in values]
            for j, (c, d) in enumerate(PAIRS):
                if i == j:
                    continue
                edge = any_of(
                    all_of([eq(left, target_left), eq(right, target_right)])
                    for left, right in values
                    for target_left, target_right in ((c, d), (d, c))
                )
                witnesses.append(f"(and (bvult s{j} s{i}) {edge})")
            assert_(any_of(witnesses))
    return "\n".join(lines) + "\n", query


def solve(problem, query, z3, timeout):
    command = [z3, "-in", "-smt2", f"-T:{timeout}"]
    with subprocess.Popen(
        command, text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE
    ) as process:
        process.stdin.write(problem + "(check-sat)\n")
        process.stdin.flush()
        status = process.stdout.readline().strip()
        if status == "sat":
            process.stdin.write("(get-value (" + " ".join(query) + "))\n")
            process.stdin.flush()
        process.stdin.close()
        model = process.stdout.read()
        exit_code = process.wait()
    if status not in {"sat", "unsat", "unknown", "timeout"} or exit_code not in (0, 101):
        raise RuntimeError(f"solver failed with code {exit_code}: {status}\n{model}")
    fields = re.findall(r"\((r_\d+|x|y) #([bx])([0-9a-f]+)\)", model)
    if status == "sat" and [name for name, _, _ in fields] != query:
        raise RuntimeError(f"unexpected model: {model}")
    return status, [int(value, 2 if base == "b" else 16) for _, base, value in fields]


def main():
    parser = argparse.ArgumentParser(description="Exact shared-cycle synthesis")
    parser.add_argument("period", type=int)
    parser.add_argument("--threshold", type=int, help="minimum avoidance length")
    parser.add_argument("--offsets", type=int, nargs=2, metavar=("X", "Y"))
    parser.add_argument("--row", help="fix the gate word over the symbols 0, 1, 2, 3")
    parser.add_argument("--z3", default="z3")
    parser.add_argument("--timeout", type=int, default=60)
    parser.add_argument("--emit", action="store_true")
    parser.add_argument("--allow-unsynchronizing", action="store_true")
    args = parser.parse_args()
    if args.period < 3 or args.threshold is not None and args.threshold < 2:
        parser.error("period must be at least three and threshold at least two")
    if args.offsets and not (0 < args.offsets[0] < args.offsets[1] < args.period):
        parser.error("offsets must satisfy 0 < X < Y < period")
    if args.row and (len(args.row) != args.period or set(args.row) - set("0123")):
        parser.error("invalid fixed row")
    rows_fixed = list(map(int, args.row)) if args.row else None
    threshold = args.threshold or 2 * args.period + 1
    problem, query = build_problem(
        args.period, threshold, args.offsets, rows_fixed, not args.allow_unsynchronizing
    )
    if args.emit:
        print(problem + "(check-sat)")
        return
    status, model = solve(problem, query, args.z3, args.timeout)
    result = f"{args.period} threshold={threshold} {status}"
    if model:
        offsets = args.offsets or model[args.period:]
        table = "".join(str(x) for x in model[:args.period])
        result += f" x={offsets[0]} y={offsets[1]} row={table}"
    print(result, flush=True)


if __name__ == "__main__":
    main()
