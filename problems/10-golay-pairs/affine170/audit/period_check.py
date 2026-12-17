#!/usr/bin/env python3
"""Check the complete filtered run and reproduce the row-count tests.

Use --last 17 for the short reference and --self-test for negative controls.
To reconstruct both records from scratch see the commands in the README.
"""
import argparse
from pathlib import Path
import sys

# Number of distinct nonzero folds from ordinary.c, checked independently
# against the frozen filtered groups and all larger submitted flags.
folds = dict(zip(range(3,26,2), (0,1,3,3,15,31,15,63,255,127,1023,1023)))
heights = (3,5,7,9,11,61,63)
records = Path(__file__).resolve().parents[1]/'records'


def validate(lines, last):
    expected = {(q,h) for q in folds if q <= last for h in heights}
    seen = {}
    for number, line in enumerate(lines,1):
        cells = line.split()
        if len(cells)!=10 or cells[0]!="period" or any(
            not cell.isascii() or not cell.isdigit() for cell in cells[1:]
        ):
            raise ValueError(f"line {number} is malformed or reports a survivor")
        q,h,raw,tested,labels,rows,total,maximum,remaining = map(int,cells[1:])
        key = q,h
        if key not in expected or key in seen:
            raise ValueError(f"line {number} has an unexpected or duplicate group {key}")
        if remaining:
            raise ValueError(f"group {key} has {remaining} survivors")
        if raw != (1 << (q-1))-1 or tested != folds[q] << (q//2):
            raise ValueError(f"group {key} has a wrong candidate count")
        m = q*h
        selectors = m//2 if h<13 else 12*q-2
        size = 2*m if h<13 else 16*q+2+((m//2)%2)
        if labels != selectors + q//2 or rows != size:
            raise ValueError(f"group {key} has wrong dimensions")
        if tested:
            if not (1 <= maximum <= rows and maximum+tested-1 <= total <= maximum*tested):
                raise ValueError(f"group {key} has impossible contradiction statistics")
        elif maximum or total:
            raise ValueError(f"group {key} has nonzero statistics without candidates")
        seen[key] = tested, labels, rows, total, maximum, remaining
    missing = sorted(expected-set(seen))
    if missing:
        raise ValueError(f"{len(missing)} missing groups, starting with {missing[:3]}")
    reference = (records/'ordinary.txt').read_text().splitlines()
    matched = set()
    for line in reference:
        if not line.startswith("f "):
            continue
        q,h,*data = map(int,line.split()[1:])
        if q > last:
            continue
        if (q,h) in matched or seen[q,h] != tuple(data):
            raise ValueError(f"group {(q,h)} disagrees with the independent run")
        matched.add((q,h))
    if matched != expected:
        raise ValueError("independent reference is incomplete")
    return len(seen), sum(v[0] for v in seen.values())


def labels25():
    # Multiplication by x in the cyclic ring of length 25 acts as a
    # binary circulant. Solve for its inverse translate by elimination.
    folded = set()
    mask = (1 << 25) - 1

    def reverse(n):
        return int(f'{n:025b}'[::-1], 2)

    for half in range(1 << 12):
        x = (1 << 12) | half | reverse(half)
        rows = {}
        for i in range(25):
            col = ((x << i) & mask) | (x >> (25-i))
            coeff = 1 << i
            while col:
                j = col.bit_length()-1
                if j not in rows:
                    rows[j] = col, coeff
                    break
                u, v = rows[j]
                col ^= u
                coeff ^= v
        if len(rows) != 25:
            continue
        col, y = 1 << 24, 0
        while col:
            u, v = rows[col.bit_length()-1]
            col ^= u
            y ^= v
        if y != reverse(y) or not ((y >> 12) & 1):
            raise ValueError('inversion symmetry failed')
        if x != y:
            folded.add((x ^ y) & 4095)
    if len(folded) != 1023 or 0 in folded:
        raise ValueError('bad fold table')
    return sorted(folded)


def checkpoints(lines):
    it = iter(lines)
    bins = labels25()
    for h in (61, 63):
        total = maximum = 0
        for i, label in enumerate(bins, 1):
            row = next(it, '').split()
            if row[:4] != ['stop', '25', str(h), str(label)] or len(row)!=8:
                raise ValueError(f'expected q=25 h={h} fold {label}')
            count, new, high, left = map(int, row[4:])
            if count != 4096*i or left or not 1 <= high <= 402 + int(h == 63):
                raise ValueError('bad fold count, maximum or failure flag')
            if high < maximum or not 4096 <= new-total <= 4096*high:
                raise ValueError('contradiction totals inconsistent')
            if high > maximum and new-total < 4095+high:
                raise ValueError('new maximum missing from totals')
            total, maximum = new, high
        if (count, total, maximum) != (4190208, 1210095587, 316) and h == 61:
            raise ValueError('h=61 check failed')
        if (count, total, maximum) != (4190208, 1212165391, 313) and h == 63:
            raise ValueError('h=63 check failed')
    if next(it, None) is not None:
        raise ValueError('extra checkpoints')
    print('Both final groups have exactly the permitted 1,023 folds, 4,096 systems each.')


def self_test():
    frozen = (records/'periods.txt').read_text().splitlines()[:56]
    if validate(frozen,17) != (56,144116):
        raise ValueError("frozen positive control did not match")
    def replace_field(idx,value):
        first = frozen[-1].split()
        first[idx] = str(value)
        return frozen[:-1]+[" ".join(first)]
    tests = [
        ("unfinished",frozen,25), ("missing",frozen[:-1],17),
        ("duplicate",frozen+[frozen[0]],17),
        ("survivor",frozen+["survivor 17 63 9"],17),
        ("unresolved",replace_field(-1,1),17),
        ("count",replace_field(4,16127),17),
        ("dimension",replace_field(5,209),17),
        ("contradiction",replace_field(7,3177925),17),
        ("impossible maximum",replace_field(8,276),17),
    ]
    for kind, lines, last in tests:
        try:
            validate(lines,last)
        except ValueError:
            continue
        raise ValueError(f"negative control {kind} slipped through")
    print(f"Frozen positive control passed. Rejected all {len(tests)} malformed or incomplete variants.")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--last",type=int,default=25,choices=tuple(folds))
    parser.add_argument("--self-test",action="store_true")
    parser.add_argument("files",type=Path,nargs="*")
    args=parser.parse_args()
    if args.self_test:
        self_test()
        checkpoints((records/'checkpoints.txt').read_text().splitlines())
        if not args.files:
            return 0
    if not args.files:
        parser.error("provide one or more log files")
    lines=(line for path in args.files for line in path.read_text().splitlines())
    groups,systems=validate(lines,args.last)
    print(f"Through q={args.last}, {groups} groups and {systems} retained systems. "
          "All log checks passed. Both transcripts agree on every group.")
    return 0


if __name__=="__main__":
    try:
        sys.exit(main())
    except (OSError,ValueError) as exc:
        print(f"Rejected. {exc}",file=sys.stderr)
        sys.exit(1)
