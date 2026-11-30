"""Find bad-law expressions for the twisted line-spread action."""

from itertools import product
import json
from pathlib import Path
from random import Random

from search import Basis, I, MUL, PRIME, affine_elements, columns, matrix, rows, scalar, table


def model(local):
    domain = PRIME if local else range(256)
    field = range(2 if local else 4)
    vectors = (1, 4, 5) if local else (1, 4, 5, 6, 7)

    def line(v):
        return min(scalar(s, v) for s in field if s)

    complement = [h for h in domain if MUL[h & 3][h >> 6] ^
                  MUL[h >> 2 & 3][h >> 4 & 3] == 1]
    d = [a | (MUL[c][c] << 2) | (c << 4) for a, c in product(field, repeat=2)]
    fibers = {v: [table[next(h for h in complement if line(columns(h)[0]) == v)][x]
                  for x in d] for v in vectors}
    residues = {v: {a: min(a ^ x for x in d_v) for a in domain}
                for v, d_v in fibers.items()}
    points = [(v, a) for v in vectors for a in sorted(set(residues[v].values()))]
    index = {point: i for i, point in enumerate(points)}
    assert len(points) == (12 if local else 80)

    def permutation(a, h):
        out = []
        for v, b in points:
            w = line(columns(table[h][matrix((v, 0))])[0])
            out.append(index[w, residues[w][a ^ table[h][b]]])
        return out

    return permutation, [index[v, 0] for v in vectors]


def search(output):
    perm, origins = model(True)
    basis = Basis()
    ground = rows(perm(I, I))
    targets = {line: ground("pair", origins[0], origins[line])
               for line in (1, 2)}
    certificates = {}
    bad = [(a, h) for a, h in affine_elements() if a in PRIME and h in PRIME]
    size = 12
    count = 0
    for a, h in bad:
        row = rows(perm(a, h))
        for i in range(size):
            specs = [(t, i, i) for t in ("one", "two")]
            specs += [("shear", i, j) for j in range(size)]
            specs += [(t, i, j) for j in range(i + 1, size) for t in ("pair", "comm")]
            for tag, i, j in specs:
                basis.insert(row(tag, i, j), (tag, a, h, i, j))
                count += 1
        for line, target in targets.items():
            if line in certificates:
                continue
            certificate = basis.certificate(target)
            if certificate is not None:
                certificates[line] = certificate
                print("origin pair", (0, line), "killed with", len(certificate),
                      "terms after", count, "rows", flush=True)
        if len(certificates) == len(targets):
            break
    if len(certificates) != len(targets):
        raise RuntimeError("no expression for at least one determinant-one target")
    output.write_text(json.dumps(certificates, separators=(",", ":")) + "\n")


def search_det2(output):
    perm, origins = model(False)
    basis = Basis()
    ground = rows(perm(66, I))
    targets = {line: ground("pair", origins[0], origins[line])
               for line in (1, 2)}
    certificates = {}
    bad = list(affine_elements())
    rng = Random(20490802)
    cache = {}
    for count in range(1, 30001):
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
                print("determinant-two origin pair", (0, line), "killed with",
                      len(certificate), "terms after", count, "rows", flush=True)
        if len(certificates) == len(targets):
            output.write_text(json.dumps(certificates, separators=(",", ":")) + "\n")
            return
    raise RuntimeError("determinant-two sample exhausted")


if __name__ == "__main__":
    search(Path(__file__).with_name("twisted-local.json"))
    search_det2(Path(__file__).with_name("twisted-det2.json"))
