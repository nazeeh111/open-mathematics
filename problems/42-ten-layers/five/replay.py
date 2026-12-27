"""Verify the five-layer obstructions and test both positive and negative cases."""

import argparse
import json

from cases import decode, encode, image, lines, require
from solve import HERE, check_all, executable, run
from support import support
from tests import experiment
from together import check_groups


def exclusions(ledger, program, native_only):
    cases = list(lines())
    require(len(cases) == len(ledger) == 122, "case count")
    tasks = [(n, rows) for n, rows, *_ in cases]
    reports = run(program, tasks, False)
    totals = {}
    for number, (data, record, result) in enumerate(zip(cases, ledger, reports), 1):
        n, rows, code, orbit, counted = data
        case = f"case {number}, width {n}"
        require(
            [n, code, orbit, counted, *result] == record, f"native mismatch in {case}"
        )
        require(result[-2] in ("wire", "boundary"), f"incomplete exclusion in {case}")
        if not native_only:
            other = support(n, image(n, rows))
            require(other == result, f"independent mismatch in {case}")
        if n not in totals:
            totals[n] = [0, 0, 0, 0, 0]
        for pos, value in enumerate((1, orbit, counted, result[1], result[2][0])):
            totals[n][pos] += value
        if number % 25 == 0:
            print(f"Replayed {number} of {len(cases)} cases", flush=True)
    require(set(totals) == set(range(7, 13)), "width range")
    require(totals[11][:3] == [55, 8174, 35696], "width eleven coverage")
    require(totals[12][:3] == [63, 29794, 140152], "width twelve coverage")
    print("n  cases  extended  represented  contexts  records")
    for n, result in totals.items():
        print(n, *result)
    print("All cases closed by local deletion. No branches.")


def controls(ledger, program):
    from check import read_network

    depths = [3, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 9, 9, 10, 11]
    require([entry[0] for entry in ledger] == list(range(4, 19)), "control list")
    tasks = []
    for n, depth in enumerate(depths, 4):
        rows = read_network(HERE.parent / "networks" / f"{n}.txt", n, depth)
        check_all(n, rows)
        tasks.append((n, rows[:-5]))
    reports = run(program, tasks, True)
    for task, data, record in zip(tasks, reports, ledger):
        n, prefix = task
        check = f"width {n}"
        require(data[:3] == record[1:4] and data[3:5] == ["survived", 0], check)
        require(data[-1] is not None, f"no completion at {check}")
        stored = record[-1]
        require(len(stored) == 5 and all(len(x) == n for x in stored), "stored layers")
        check_all(n, prefix + [decode(x) for x in stored])
        check_all(n, prefix + data[-1])
        if n == 18:
            reread = read_network(HERE / "eleven.txt", 18, 11)
            require(
                [encode(row, n) for row in reread]
                == [encode(row, n) for row in prefix] + stored,
                "eleven-layer witness",
            )
    print("Rebuilt five layers and checked all binary inputs at widths 4 through 18.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--native-only",
        action="store_true",
        help="skip the second, slower support calculation",
    )
    args = parser.parse_args()
    cert = json.loads((HERE / "certificate.json").read_text())
    require(set(cert) == {"exclusions", "controls", "basis"}, "certificate sections")
    with executable() as program:
        exclusions(cert["exclusions"], program, args.native_only)
        groups = json.loads((HERE / "groups.json").read_text())
        check_groups(groups, cert["exclusions"], program, args.native_only)
        controls(cert["controls"], program)
    require(list(experiment()) == cert["basis"], "test set comparison")
    print("All tested endings gave the same result on the basis and the full image.")
    if args.native_only:
        print("The independent Python support calculation was skipped.")
    else:
        print("Both implementations agreed on every count and every exclusion.")


if __name__ == "__main__":
    main()
