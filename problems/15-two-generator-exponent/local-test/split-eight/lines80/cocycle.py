"""Find bad-law expressions for the graph-cocycle action on line residues."""

from itertools import product
import json
from pathlib import Path
from random import Random

from search import Basis, I, MUL, PRIME, affine_elements, columns, matrix, rows, scalar, table


def model(local, twisted=False):
    domain = PRIME if local else range(256)
    field = range(2 if local else 4)
    vectors = (1, 4, 5) if local else (1, 4, 5, 6, 7)

    def line(v):
        return min(scalar(s, v) for s in field if s)

    complement = [h for h in domain if MUL[h & 3][h >> 6] ^
                  MUL[h >> 2 & 3][h >> 4 & 3] == 1]
    rep = {v: next(h for h in complement if columns(h)[0] == v) for v in vectors}
    inverse = {v: next(h for h in complement if table[h][rep[v]] == I) for v in vectors}
    if twisted:
        d = [a | (MUL[c][c] << 2) | (c << 4) for a, c in product(field, repeat=2)]
    else:
        d = [a | (b << 2) for a, b in product(field, repeat=2)]
    fibers = {v: [table[rep[v]][x] for x in d] for v in vectors}
    residues = {v: {a: min(a ^ x for x in d_v) for a in domain}
                for v, d_v in fibers.items()}
    points = [(v, a) for v in vectors for a in sorted(set(residues[v].values()))]
    index = {point: i for i, point in enumerate(points)}

    def permutation(a, h):
        transitions = {}
        for v in vectors:
            w = line(columns(table[h][matrix((v, 0))])[0])
            k = table[inverse[w]][table[h][rep[v]]]
            assert k & 48 == 0
            t = MUL[k & 3][k >> 2 & 3]
            lift = MUL[t][t] << 2 if twisted else t << 4
            correction = table[rep[w]][lift]
            transitions[v] = w, a ^ correction
        return [index[w, residues[w][offset ^ table[h][b]]]
                for v, b in points for w, offset in (transitions[v],)]

    assert len(points) == (12 if local else 80)
    return permutation, [index[v, 0] for v in vectors], points


def local_certificates(twisted, full, full_origins):
    perm, origins, points = model(True, twisted)
    ground = rows(perm(I, I))
    targets = {line: ground("pair", origins[0], origins[line]) for line in (1, 2)}
    full_origin = dict(zip((1, 4, 5), full_origins))
    embed = [full(a, I)[full_origin[v]] for v, a in points]
    basis = Basis()
    certificates = {}
    for a, h in affine_elements():
        if a not in PRIME or h not in PRIME:
            continue
        row = rows(perm(a, h))
        for i in range(12):
            specs = [(tag, i, i) for tag in ("one", "two")]
            specs += [("shear", i, j) for j in range(12)]
            specs += [(tag, i, j) for j in range(i + 1, 12) for tag in ("pair", "comm")]
            for tag, i, j in specs:
                basis.insert(row(tag, i, j), (tag, a, h, i, j))
        for line, target in targets.items():
            key = f"{I}:{line}"
            if key in certificates:
                continue
            certificate = basis.certificate(target)
            if certificate is not None:
                certificates[key] = [[c, tag, a, h, embed[i], embed[j]]
                                     for c, tag, a, h, i, j in certificate]
                print("target", key, "killed with", len(certificate), "local terms")
        if len(certificates) == len(targets):
            return certificates
    raise RuntimeError("local graph search failed")


def search(twisted):
    perm, origins, _ = model(False, twisted)
    basis = Basis()
    translations = (I, 66) if twisted else (I,)
    targets = {}
    for translation in translations:
        ground = rows(perm(translation, I))
        for line in (range(1, 4) if translation == I else range(1, 5)):
            targets[f"{translation}:{line}"] = ground("pair", origins[0], origins[line])
    certificates = local_certificates(twisted, perm, origins)
    bad = list(affine_elements())
    rng = Random(20490803)
    cache = {}
    for count in range(1, 40001):
        a, h = rng.choice(bad)
        i, j = (rng.randrange(80) for _ in range(2))
        tag = rng.choice(("one", "two", "pair", "pair", "comm", "shear"))
        if (a, h) not in cache:
            cache[a, h] = rows(perm(a, h))
        basis.insert(cache[a, h](tag, i, j), (tag, a, h, i, j))
        if count % 500:
            continue
        for line, target in targets.items():
            if line in certificates:
                continue
            certificate = basis.certificate(target)
            if certificate is not None:
                certificates[line] = certificate
                print("target", line, "killed with", len(certificate),
                      "terms after", count, "rows", flush=True)
        if len(certificates) == len(targets):
            return certificates
    raise RuntimeError("sample exhausted before proving every target")


if __name__ == "__main__":
    for twisted in (False, True):
        result = search(twisted)
        filename = "twisted-cocycle.json" if twisted else "cocycle.json"
        Path(__file__).with_name(filename).write_text(
            json.dumps(result, separators=(",", ":")) + "\n")
