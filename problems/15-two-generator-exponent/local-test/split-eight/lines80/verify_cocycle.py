"""Verify graph-cocycle expressions with explicit left cosets of the stabilizer."""

from collections import Counter
from itertools import product
import json
from pathlib import Path

from verify import (
    BINARY, IDENTITY, canonical_model, determinant,
    entries, gf4, multiply, row, vector,
)


def cosets(local, twisted):
    domain = BINARY if local else range(256)
    complement = [h for h in domain if determinant(h) == 1]
    table = {h: [multiply(h, a) for a in range(256)] for h in complement}

    def mul(g, k):
        a, h = g
        b, j = k
        return a ^ table[h][b], table[h][j]

    stabilizer = []
    if twisted:
        d = [a for a in domain
             if (e := entries(a))[3] == 0 and e[1] == gf4(e[2], e[2])]
    else:
        d = [a for a in domain if entries(a)[2:] == [0, 0]]
    for h in complement:
        r, b, c, _ = entries(h)
        if c == 0:
            t = gf4(r, b)
            lift = (gf4(t, t) << 2) if twisted else (t << 4)
            for translation in d:
                stabilizer.append((translation ^ lift, h))
    members = set(stabilizer)
    assert all(mul(g, k) in members for g, k in product(stabilizer, repeat=2))
    lines = [line for line, x, y in canonical_model(local)[0] if x == y == 0]
    points = []
    owners = {}
    origins = []
    for line in lines:
        first = min(line - {0})
        h = next(h for h in complement if entries(h)[0] == vector(first)[0]
                 and entries(h)[2] == vector(first)[1])
        origins.append(len(points))
        for a in domain:
            g = (a, h)
            if g in owners:
                continue
            j = len(points)
            points.append(g)
            for k in stabilizer:
                entry = mul(g, k)
                assert entry not in owners
                owners[entry] = j
    size = 12 if local else 80
    assert len(points) == size and len(owners) == len(domain) * len(complement)

    def apply(a, h, j):
        return owners[mul((a, h), points[j])]

    return apply, owners, points, origins


def verify(path, twisted):
    apply, owners, points, origins = cosets(False, twisted)
    loc_apply, _, loc_points, _ = cosets(True, twisted)
    embed = [owners[point] for point in loc_points]
    assert embed == sorted(set(embed)) and len(embed) == 12
    for a, h in product(BINARY, repeat=2):
        if determinant(h) == 1:
            for i in range(12):
                assert apply(a, h, embed[i]) == embed[loc_apply(a, h, i)]

    certificates = json.loads(path.read_text())
    expected = {"65:1", "65:2", "65:3"}
    if twisted:
        expected.update(f"66:{line}" for line in range(1, 5))
    assert set(certificates) == expected
    for key, cert in certificates.items():
        shift, line = map(int, key.split(":"))
        total = Counter()
        for c, tag, a, h, i, j in cert:
            assert c in (1, 2, 3) and 0 <= a < 256 and 0 <= h < 256
            assert determinant(h) == 1 and multiply(h, h) == IDENTITY
            assert h != IDENTITY or determinant(a) == 0
            assert 0 <= i < len(points) and 0 <= j < len(points)
            for k, value in row(apply, a, h, tag, i, j).items():
                total[k] += c * value
        target = row(apply, shift, IDENTITY, "pair", origins[0], origins[line])
        assert target and {k: a % 4 for k, a in total.items() if a % 4} == target
        print(f"Verified {key} with {len(cert)} terms in {path.name}.")


def normalized_classes(twisted):
    """Check all values on the unipotent generator after torus normalization."""
    h_set = {h for h in range(256) if determinant(h) == 1 and entries(h)[2] == 0}
    if twisted:
        spread = [a for a in range(256)
                  if (e := entries(a))[3] == 0 and e[1] == gf4(e[2], e[2])]
    else:
        spread = [a for a in range(256) if entries(a)[2:] == [0, 0]]
    representatives = [min(a ^ v for v in spread) for a in range(256)]
    assert all(representatives[multiply(h, v)] == 0 for h, v in product(h_set, spread))
    solutions = set()
    for unipotent_value in set(representatives):
        values = {IDENTITY: 0}
        pending = [IDENTITY]
        for h in pending:
            for generator, value in ((69, unipotent_value), (194, 0)):
                k = multiply(h, generator)
                candidate = representatives[values[h] ^ multiply(h, value)]
                if k not in values:
                    values[k] = candidate
                    pending.append(k)
                elif candidate != values[k]:
                    break
            else:
                continue
            break
        else:
            assert set(values) == h_set
            assert all(values[multiply(h, k)] ==
                       representatives[values[h] ^ multiply(h, values[k])]
                       for h, k in product(h_set, repeat=2))
            solutions.add(unipotent_value)
    if twisted:
        assert solutions == {0, 4, 8, 12}
    else:
        assert solutions == {16 * x for x in range(16)}
    print(f"Verified {len(solutions)} torus-normalized cocycles for "
          f"{'twisted' if twisted else 'ordinary'} spread.")


if __name__ == "__main__":
    normalized_classes(False)
    normalized_classes(True)
    verify(Path(__file__).with_name("cocycle.json"), False)
    verify(Path(__file__).with_name("twisted-cocycle.json"), True)
