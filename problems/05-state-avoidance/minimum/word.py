"""Replay a gate word by following the transition rows, independently of search.cpp."""

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
TABLE = HERE.parent / "resolution" / "dfa.json.gz"
SHA256 = "8756226cb77871dbf07977019c9684fc9c1bd788d727b5695592b3fb285f52ad"
# Each triple is (number of anchors, start of bit window, clock period).
CASES = {"original": (512, 9216, 10240), "small": (128, 1024, 1152),
         "written": (224, 1792, 2016)}
WITNESS = (0, 9200, 1, 9183, 2, 9151, 3, 9098, 9216)


def family(n):
    """Choose the largest eligible K without using floating-point logs."""
    if n < 49:
        raise ValueError("the all-sizes construction starts at 49 states")
    k = 2
    while True:
        u = 1 << (k + 1)
        if 2 * (k + 2) * u * (u - 2) + 1 > n:
            break
        k += 1
    m = (1 << k) * ((1 << k) - 2)
    period = ((n - 1) // (2 * m)) * m
    return m, period - m, period, k, n - 2 * period - 1


def construct(m, start, period, k=4, extra=0):
    """Rows ordered q, outer, guard, optional copies of outer anchors."""
    a, b = [period + 1], [0]
    for base in (1, period + 1):
        for phase in range(period):
            b.append(base + (phase + 1) % period)
            if base != 1:
                a.append(int(phase == start))
            elif start <= phase < start + m:
                j = phase - start
                a.append(1 + 2*j % m if j & (1 << (k - 1)) else 0)
            else:
                a.append(1 + phase % m)
    # Redirect distinct pre-window edges. Duplicate the *modified* outgoing
    # edges of each corresponding anchor, so one letter coalesces each fiber.
    for j in range(extra):
        a[1+j] = 2 * period + 1 + j
    for j in range(extra):
        a.append(a[1+j % m])
        b.append(b[1+j % m])
    return {"number_of_states": len(a), "target": 0, "a": a, "b": b}


def original(path=TABLE):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != SHA256:
        raise ValueError("published table digest differs from the November table")
    table = json.loads(gzip.decompress(data))
    if table != construct(*CASES["original"]):
        raise ValueError("published rows disagree with the transition rule")
    return table


class Replay:
    def __init__(self, table, period):
        self.a = table["a"]
        self.period = period
        self.powers = [table["b"]]
        while 1 << len(self.powers) <= self.period:
            p = self.powers[-1]
            self.powers.append([p[x] for x in p])

    def image(self, runs):
        # After two starts meet, every continuation is identical. Keep the
        # first start for each current state so failure has a concrete trace.
        image = dict(enumerate(range(len(self.a))))
        for count in runs:
            if type(count) is not int or count < 0:
                raise ValueError("expected nonnegative clock exponents")
            # A copied state can require one step to enter the clock cycle.
            phase = 0 if count == 0 else 1 + (count - 1) % self.period
            for bit, row in enumerate(self.powers):
                if phase & (1 << bit):
                    advanced = {}
                    for state, first in image.items():
                        advanced.setdefault(row[state], first)
                    image = advanced
            merged = {}
            for state, first in image.items():
                merged.setdefault(self.a[state], first)
            image = merged
        return image


def report(engine, runs):
    image = engine.image(runs)
    return {"starts": len(engine.a), "clock_runs": list(runs),
            "length": len(runs) + sum(runs), "image": sorted(image),
            "avoids_zero": 0 not in image, "failing_start": image.get(0)}


def exponent(token):
    if not token.isascii() or not token.isdecimal():
        raise ValueError("use a nonnegative decimal exponent for each gate")
    return int(token)


def catalog(engine, path):
    words = set()
    for line_no, line in enumerate(path.read_text(encoding="ascii").splitlines(), 1):
        runs = tuple(map(exponent, line.split()))
        if runs in words or sum(runs) + len(runs) != 45863:
            raise ValueError(f"line {line_no} repeats a word or has the wrong length")
        first = engine.image(runs).get(0)
        if first is not None:
            raise ValueError(f"line {line_no} sends start {first} to 0")
        words.add(runs)
    if len(words) != 210 or WITNESS not in words:
        raise ValueError("expected 210 distinct words including the worked example")
    print(f"Replayed {len(words)} distinct words of length 45863 on all {len(engine.a)} starts.")


def main(argv=None):
    p = argparse.ArgumentParser(description="Test whether a word avoids state 0. Each integer t means b^t a.")
    p.add_argument("runs", type=exponent, nargs="*", metavar="t", help="clock runs in order, including 0 for a single gate")
    instance = p.add_mutually_exclusive_group()
    instance.add_argument("--case", choices=CASES, help="default is the published 20,481-state example")
    instance.add_argument("--size", type=exponent, help="generate a family member on exactly N >= 49 states", metavar="N")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--table", action="store_true", help="emit the transition rows as JSON")
    mode.add_argument("--catalog", action="store_true", help="check every word in shortest.txt on the published rows")
    mode.add_argument("--parameters", action="store_true", help="show construction and bounds without allocating rows")
    mode.add_argument("--json", action="store_true", help="emit one replay as JSON")
    args = p.parse_args(argv)
    if (args.table or args.catalog or args.parameters) and args.runs:
        p.error("choose a word or a table operation")
    case = ("family" if args.size is not None else args.case or "original")
    if args.catalog and case != "original":
        p.error("the catalog belongs to the original table")
    try:
        params = family(args.size) if case == "family" else (*CASES[case], 4, 0)
        m, start, period, k, extra = params
        default = WITNESS if case == "original" else (0,) + (start,)*k + (1 << (k-1), start)
        if args.parameters:
            lower = (k+1)*start - k*m + 2*k + 2
            print(json.dumps({"states": 2*period+1+extra, "K": k, "m": m, "T": start,
                              "D": period, "copies": extra, "block_lower": lower,
                              "avoiding_upper": sum(default) + len(default), "clock_runs": default}))
            return 0
        table = original() if case == "original" else construct(*params)
        if args.table:
            print(json.dumps(table, separators=(",", ":")))
            return 0
        engine = Replay(table, period)
        if args.catalog:
            catalog(engine, HERE / "shortest.txt")
            return 0
        result = report(engine, args.runs or default)
    except (ValueError, OSError) as e:
        p.error(str(e))
    if args.json:
        print(json.dumps(result))
    else:
        print("Clock runs (each followed by a)", *result["clock_runs"])
        print(f'{result["starts"]:,} starts, {result["length"]:,} letters, {len(result["image"])} final states')
        if result["avoids_zero"]:
            print("Avoids 0. Final image", *result["image"])
        else:
            print(f'Start {result["failing_start"]} ends at 0.')
    return 0 if result["avoids_zero"] else 1


if __name__ == "__main__":
    sys.exit(main())
