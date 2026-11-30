"""List exact parity-feasible half-lengths for a fixed reflected swap.

Below cutoff the half-lengths are listed individually. At or above cutoff
each listed residue stands for an infinite arithmetic progression modulo period.
"""
import argparse
import json


def feasible(p, r):
    j = p - r - 1
    s = ((1 << p) - 1) ^ (1 << j) ^ (1 << (p + r))
    basis = {}
    for lag in range(1, p + r + 1):
        starts = s & (s >> lag)
        equation = ((starts ^ (starts << lag)) << 1) | (starts.bit_count() % 2)
        while equation > 1:
            i = equation.bit_length() - 1
            if i not in basis:
                basis[i] = equation
                break
            equation ^= basis[i]
        if equation == 1:
            return False
    return True


def classify(r):
    if r < 0:
        raise ValueError("negative swap offset")
    period = 4 * (2 * r + 1)
    cutoff = 4 * period + r + 1
    return {
        "offset": r, "distance": 2 * r + 1,
        "period": period, "cutoff": cutoff,
        "below": [p for p in range(r + 1, cutoff) if feasible(p, r)],
        "residues": sorted(p % period for p in range(cutoff, cutoff + period)
                           if feasible(p, r)),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("offset", type=int, nargs="+")
    for r in parser.parse_args().offset:
        print(json.dumps(classify(r)))
