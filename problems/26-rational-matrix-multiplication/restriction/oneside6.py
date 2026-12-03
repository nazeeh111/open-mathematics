"""Bounded one-sided slack search on the 73-product p6 seeds."""
import argparse
from collections import Counter
import json
from pathlib import Path
import random
import sys

from project import basis, dot, eye, extend, kill_spaces, load, matrices, perp

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import verify


P = 101


def transpose(v, n):
    return [x for col in zip(*(v[i:i+n] for i in range(0, len(v), n))) for x in col]


def orient(terms, side):
    if side:
        return [[transpose(a, 4), transpose(c, 4), transpose(b, 6)]
                for a, b, c in terms]
    return terms


def features(terms, plane):
    left = perp(plane, 6)
    gram = [[dot(a,b) for b in left] for a in left]
    inverse = [row[4:] for row in basis([row + list(unit)
                                        for row,unit in zip(gram, eye(4))])]
    right = [[dot(col, x) for col in zip(*left)] for x in zip(*inverse)]
    assert [[dot(a,b) for b in right] for a in left] == [list(x) for x in eye(4)]
    fixed, output = matrices(terms, 6)
    projected = [[dot(r, l) for r in term for l in left] for term in fixed]
    forms = [[dot(row, h) for h in plane for row in w]
             + [dot(row, r) for row in w for r in right] for w in output]
    return projected, forms


def mod(v):
    return v.numerator * pow(v.denominator, -1, P) % P


def proposal(forms, rng, deterministic, greedy):
    rows = forms.copy()
    inds = []
    weights = [1 if deterministic else rng.randint(1, 5) for _ in rows]
    cutoff = 8 if greedy or rng.randrange(4) else rng.randrange(5, 9)
    best_score, best_inds = 0, ()
    for _ in range(cutoff + 1):
        score = sum(not any(row[8:]) for row in rows)
        if score > best_score:
            best_score, best_inds = score, tuple(sorted(inds))
        if len(inds) == cutoff:
            break
        pivots = []
        for i, row in enumerate(rows):
            p = next((j for j in range(8) if row[j]), None)
            if p is not None:
                pivots.append((i, p))
        if not pivots:
            break
        if greedy:
            keyed = []
            counts = Counter()
            for i, p in pivots:
                scale = pow(rows[i][p], -1, P)
                key = tuple(x * scale % P for x in rows[i])
                keyed.append((i, p, key))
                counts[key] += weights[i]
            i,p,_ = max(keyed, key=lambda ipk: counts[ipk[2]])
        else:
            i,p = rng.choice(pivots)
        pivot = [x * pow(rows[i][p], -1, P) % P for x in rows[i]]
        rows = [[(x - row[p] * y) % P for x,y in zip(row,pivot)]
                if row[p] else row for row in rows]
        inds.append(i)
    return best_score, best_inds


def exact(terms, projected, forms, slots):
    fit = basis(forms[i] for i in slots)
    pivots = {next(i for i,x in enumerate(row) if x):row[8:] for row in fit}
    if any(i >= 8 for i in pivots):
        return None
    result = []
    for (a,_,_), b, row in zip(terms, projected, forms):
        adjusted = [x - sum(row[i] * v[j] for i,v in pivots.items())
                    for j,x in enumerate(row[8:])]
        if any(b) and any(adjusted):
            result.append([a,b,adjusted])
    return result


def search(path, max_planes, starts):
    initial = load(path)
    rng = random.Random(73)
    print(path.name, flush=True)
    verified = None
    totals = [0, 0, 0]
    for side in (0, 1):
        terms = orient(initial, side)
        fixed, _ = matrices(terms, 6)
        spaces = kill_spaces(fixed, 2)
        planes = {extend(e, (), 2, 6) for e in spaces}
        planes = sorted(planes, key=lambda e: (-spaces.get(e, 0).bit_count(), e))
        print("side", side, "generated planes", len(planes), flush=True)
        for plane in planes[:max_planes]:
            totals[0] += 1
            b, forms = features(terms, plane)
            live = [i for i, row in enumerate(b) if any(row)]
            deleted = len(terms) - len(live)
            reduced = [[mod(x) for x in forms[i]] for i in live]
            candidates = [(0, ())]
            for trial in range(starts):
                candidates.append(proposal(reduced, rng, trial == 0, trial % 2 == 0))
            totals[1] += starts
            for score, indices in sorted(set(candidates), reverse=True):
                if verified is not None and deleted + score <= len(terms) - verified:
                    break
                totals[2] += 1
                slots = [live[i] for i in indices]
                result = exact(terms, b, forms, slots)
                if result is not None and (verified is None or len(result) < verified):
                    output = Path(__file__).with_name(f"oneside6-{path.stem}.json")
                    output.write_text(json.dumps(result, default=str) + "\n")
                    verify(output, len(result))
                    verified = len(result)
                    print("verified", verified, "side", side, "fixed deletions", deleted,
                          "plane", [[str(x) for x in row] for row in plane],
                          "slots", [i+1 for i in slots], flush=True)
    print("planes, proposals, exact fits:", totals, "best terms:", verified, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seeds", type=Path, nargs="+")
    parser.add_argument("--planes", type=int, default=24)
    parser.add_argument("--starts", type=int, default=24)
    args = parser.parse_args()
    for seed in args.seeds:
        search(seed, args.planes, args.starts)
