"""Extract exact rational Cloudroom representatives and compare invariant profiles."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
import json
from pathlib import Path
import sys
import tarfile

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from flips import attachments, group_shared, load, normalize as primitive, rank_mod, verify


def exact_rank(rows):
    pivots = {}
    for row in rows:
        row = list(map(Fraction, row))
        for i, pivot in pivots.items():
            if row[i]:
                row = [x - row[i] * y for x, y in zip(row, pivot)]
        i = next((i for i, x in enumerate(row) if x), None)
        if i is not None:
            pivots[i] = [x / row[i] for x in row]
    return len(pivots)


def profile(terms):
    pair_groups = group_shared(terms)
    lines = list(attachments(terms))
    matrices = [tuple([v[i:i+4] for i in range(0, 16, 4)] for v in vectors)
                for vectors, _ in terms]
    ranks = [tuple(exact_rank(m) for m in term) for term in matrices]
    per_mode = [
        (tuple(sorted(len(indices) for (mode, _), indices in pair_groups.items() if mode == i)),
         sum(mode == i for mode, *_ in lines)) for i in range(3)]
    def combined_rank(a, b, bound):
        rows = [*a, *b]
        modular = rank_mod(rows)
        return modular if modular == bound else exact_rank(rows)

    # The unordered pair of row/column span dimensions also handles transposition.
    pair_ranks = []
    for i, j in combinations(range(len(terms)), 2):
        coordinates = []
        for mode in range(3):
            a, b = matrices[i][mode], matrices[j][mode]
            bound = min(4, ranks[i][mode] + ranks[j][mode])
            dimensions = (combined_rank(a, b, bound),
                          combined_rank(list(zip(*a)), list(zip(*b)), bound))
            coordinates.append(tuple(sorted(dimensions)))
        pair_ranks.append(coordinates)
    return min((tuple(per_mode[i] for i in order),
                tuple(sorted(Counter(tuple(term[i] for i in order) for term in ranks).items())),
                tuple(sorted(Counter(tuple(term[i] for i in order) for term in pair_ranks).items())))
               for order in permutations(range(3)))


def normalize(value):
    q = Fraction(value)
    return q.numerator if q.denominator == 1 else str(q)


def transpose_factor(v):
    return [v[4 * (j % 4) + j // 4] for j in range(16)]


def check_shear(terms):
    verify(terms)
    assert len(terms) == 48 and not group_shared(terms)
    triples = list(attachments(terms))
    covered = [i for _, *triple in triples for i in triple]
    assert len(triples) == 12 and len(set(covered)) == len(covered)
    assert all(mode == 0 for mode, *_ in triples)
    for _, *triple in triples:
        for mode in range(3):
            vectors = [v[mode] for v, _ in terms]
            members = [vectors[i] for i in triple]
            rank = 2 if mode == 0 else 3
            assert rank_mod(members) == rank
            for i, v in enumerate(vectors):
                if i not in triple:
                    assert rank_mod([*members, v]) == rank + 1
    print("Verified shear q=2: 48 terms, no shared factors, 12 isolated triples.")


def main():
    directory = Path(__file__).resolve().parent
    if len(sys.argv) == 1:
        check_shear(load(directory / "cloudroom-shear-2.json"))
        return
    known = [directory.parent / "baseline48.json"]
    if (directory / "plinopt204.json").is_file():
        known.append(directory / "plinopt204.json")
    profiles = {}
    for path in known:
        signature = profile(load(path))
        print(path.name, signature[:2], len(signature[2]), "profile match:", profiles.get(signature))
        profiles.setdefault(signature, path.name)
    with tarfile.open(sys.argv[1]) as archive:
        prefix = "4x4x4_rank48_seeds/"
        manifest = json.load(archive.extractfile(prefix + "manifest.json"))["seeds"]
        print("Archive families:", Counter(seed["family"] for seed in manifest))
        representatives = {}
        for seed in manifest:
            if seed["field"] != "Q":
                continue
            key = seed["family"], seed["q"]
            old = representatives.get(key)
            if old is None or (seed["cyclic_shift"], seed["symmetry_index"]) < (
                    old["cyclic_shift"], old["symmetry_index"]):
                representatives[key] = seed
        for key, seed in representatives.items():
            source = json.load(archive.extractfile(prefix + seed["file"]))
            # Archive stores the third mode as a trace factor in the cyclic order.
            terms = [[list(map(normalize, u)), list(map(normalize, v)),
                      list(map(normalize, transpose_factor(w)))]
                     for u, v, w in zip(source["u"], source["v"], source["w"])]
            assert len(terms) == 48
            family, q = key
            output = directory / ("cloudroom-" + family + "-" + q.replace("/", "_") + ".json")
            factors = []
            for term in terms:
                (s, u), (t, v), (r, w) = [primitive(tuple(map(Fraction, vector))) for vector in term]
                factors.append(((u, v, w), s*t*r))
            verify(factors)
            signature = profile(factors)
            print(output.name, seed["file"], signature[:2], len(signature[2]),
                  "profile match:", profiles.get(signature))
            if signature not in profiles:
                output.write_text("[\n" + ",\n".join(json.dumps(t) for t in terms) + "\n]\n")
            profiles.setdefault(signature, output.name)


if __name__ == "__main__":
    main()
