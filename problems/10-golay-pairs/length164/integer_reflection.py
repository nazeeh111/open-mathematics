"""Recover every extra second selector, then test the original sparse sign equations."""
from collections import Counter
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from golay_support import product, star
from search116 import regular_masks, parity_space
from signs_mod8 import classify


def lag_certificate(s, t):
    """Produce and directly verify a contradiction from ordinary same-color edges."""
    basis = {}
    source = {}
    for lag in range(1, 164):
        edges = [(i, i+lag) for i in range(164-lag)
                 if s >> i & 1 and s >> (i+lag) & 1
                 and ((t >> i) ^ (t >> (i+lag))) & 1 == 0]
        assert len(edges) % 2 == 0
        source[lag] = edges
        incidence = 0
        for a, b in edges:
            incidence ^= (1 << a) ^ (1 << b)
        rhs = (len(edges) // 2) % 2
        used = 1 << lag
        while incidence:
            pivot = (incidence & -incidence).bit_length()-1
            if pivot not in basis:
                basis[pivot] = incidence, rhs, used
                break
            coefficients, bit, labels = basis[pivot]
            incidence ^= coefficients
            rhs ^= bit
            used ^= labels
        else:
            if rhs:
                selected = [k for k in source if used >> k & 1]
                degree = Counter()
                edge_count = 0
                for k in selected:
                    edge_count += len(source[k])
                    for a, b in source[k]:
                        degree.update((a, b))
                assert edge_count % 4 == 2 and all(v % 2 == 0 for v in degree.values())
                return selected
    raise ValueError("no lag parity contradiction")


def first_selector(index):
    low = (index << 1) | 1
    block = low | star(low, 41)
    half = block | ((((1 << 41) - 1) ^ block) << 41)
    return half | (half << 82)


def replay(path, output=None):
    regular = regular_masks(164)
    default = (1 << 82) - 1
    full = (1 << 164) - 1
    dimensions = Counter()
    counts = Counter()
    seen = set()
    for record in path.read_text().splitlines():
        index, dimension = map(int, record.split())
        assert 0 <= index < 2**20 and index not in seen and dimension > 0
        seen.add(index)
        s = first_selector(index)
        u, generators = parity_space(s, 164)
        assert dimension == len(generators)
        dimensions[dimension] += 1
        if s in regular:
            counts["regular_first"] += 1
            continue
        words = set()
        for k in range(1 << dimension):
            if k:
                u ^= generators[(k & -k).bit_length()-1]
            t = (s ^ u) | star(u, 164)
            assert t not in words and t & 1 and t ^ star(t, 164) == full
            assert product(s,t) == product(full,s&t)
            words.add(t)
            if t != default:
                status = "regular_second" if t in regular else classify(164,s,t,12)[0]
                counts[status] += 1
                if status == "parity":
                    lags = lag_certificate(s, t)
                    if output is not None:
                        print(index, hex(s), hex(t), ",".join(map(str,lags)), sep="\t", file=output)
                if status not in ("regular_second","parity","mod8","exact"):
                    raise RuntimeError((index,hex(s),hex(t),status))
        assert default in words
    assert counts["regular_first"] == 2
    return {"total_first":2**20, "first_with_extras":len(seen),
            "first_by_positive_dimension":dict(sorted(dimensions.items())),
            "counts":dict(sorted(counts.items()))}


if __name__ == "__main__":
    import argparse
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("dimensions", type=Path)
    cli.add_argument("--certificates", type=Path)
    args = cli.parse_args()
    if args.certificates:
        with args.certificates.open("w") as f:
            result = replay(args.dimensions, f)
    else:
        result = replay(args.dimensions)
    print(json.dumps(result, sort_keys=True))
