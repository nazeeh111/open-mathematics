"""Replay the local certificate after embedding its points in the full line action."""

from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
import json
from pathlib import Path

affine_verifier = spec_from_file_location(
    "affine_verifier", Path(__file__).resolve().parents[1] / "affine256" / "verify.py"
)
reference = module_from_spec(affine_verifier)
affine_verifier.loader.exec_module(reference)
BINARY, IDENTITY = reference.BINARY, reference.IDENTITY
determinant, entries, gf4, multiply, row = (
    reference.determinant, reference.entries, reference.gf4, reference.multiply, reference.row
)


def vector(label):
    return label & 3, label >> 2


def label(v):
    return v[0] | (v[1] << 2)


def column_matrix(left, right):
    return left[0] | (right[0] << 2) | (left[1] << 4) | (right[1] << 6)


def canonical_model(binary):
    vectors = (0, 1, 4, 5) if binary else range(16)
    parts = []
    for v in vectors:
        if v == 0 or any(v in line for line in parts):
            continue
        line = frozenset(w for w in vectors if determinant(
            column_matrix(vector(v), vector(w))) == 0)
        parts.append(line)
    points = []
    for line in parts:
        reps = sorted({min(v ^ w for w in line) for v in vectors})
        points.extend((line, x, y) for x, y in product(reps, repeat=2))

    def transform(a, h, state):
        line, x, y = state
        transformed = frozenset(
            label(entries(multiply(h, column_matrix(vector(v), (0, 0))))[::2])
            for v in line
        )
        result = entries(a ^ multiply(h, column_matrix(vector(x), vector(y))))
        return (transformed, min(label(result[::2]) ^ v for v in transformed),
                min(label(result[1::2]) ^ v for v in transformed))

    return points, transform


def check(path):
    local, local_act = canonical_model(True)
    full, full_act = canonical_model(False)
    indices = {point: i for i, point in enumerate(full)}
    embed = []
    for line, x, y in local:
        expanded = next(L for L, _, _ in full if line <= L)
        embed.append(indices[expanded, min(x ^ v for v in expanded),
                             min(y ^ v for v in expanded)])
    assert len(local) == len(set(embed)) == 12
    assert len(full) == 80
    assert all(embed[i] < embed[i + 1] for i in range(len(embed) - 1))

    def apply(a, h, i):
        return indices[full_act(a, h, full[i])]

    for a, h in product(BINARY, repeat=2):
        if determinant(h) == 1:
            for i, point in enumerate(local):
                assert apply(a, h, embed[i]) == embed[local.index(local_act(a, h, point))]

    certificate = json.loads(path.read_text())
    total = Counter()
    for coefficient, tag, a, h, i, j in certificate:
        assert coefficient in (1, 2, 3) and a in BINARY and h in BINARY
        assert determinant(h) == 1 and multiply(h, h) == IDENTITY
        assert h != IDENTITY or determinant(a) == 0
        assert 0 <= i < len(local) and 0 <= j < len(local)
        for k, value in row(apply, a, h, tag, embed[i], embed[j]).items():
            total[k] += coefficient * value

    origins = [indices[line, 0, 0] for line in (frozenset((0, 1, 2, 3)),
                                               frozenset((0, 4, 8, 12)))]
    target = row(apply, IDENTITY, IDENTITY, "pair", *origins)
    assert target and all(a == 2 for a in target.values())
    assert {k: v % 4 for k, v in total.items() if v % 4} == target
    print(f"Verified {len(certificate)} terms in the full 80-point action.")
    print(f"Checked equivariance on all {len(local)} local points and 96 subgroup elements.")


def twisted_model():
    lines = [line for line, x, y in canonical_model(False)[0] if x == y == 0]
    complement = [h for h in range(256) if determinant(h) == 1]
    spread = {a for a in range(256)
              if (e := entries(a))[3] == 0 and e[1] == gf4(e[2], e[2])}

    def carries(h, line):
        return entries(h)[0] | (entries(h)[2] << 2) in line

    fibers = {}
    for line in lines:
        images = {frozenset(multiply(h, a) for a in spread)
                  for h in complement if carries(h, line)}
        assert len(images) == 1
        fibers[line] = next(iter(images))
    assert all(len(fibers[line]) == 16 for line in lines)
    assert all(fibers[L] & fibers[M] == {0} for L in lines for M in lines if L != M)

    def points(domain, allowed_lines):
        return [(line, b) for line in allowed_lines for b in
                sorted({min(a ^ v for v in fibers[line] if v in domain) for a in domain})]

    full = points(range(256), lines)
    local = points(BINARY, [line for line in lines if any(v in (1, 4, 5) for v in line)])
    labels = {point: i for i, point in enumerate(full)}
    embed = [labels[line, min(a ^ v for v in fibers[line])] for line, a in local]
    _, act_line = canonical_model(False)

    def apply(a, h, i):
        line, b = full[i]
        new_line = act_line(0, h, (line, 0, 0))[0]
        return labels[new_line, min(a ^ multiply(h, b) ^ v for v in fibers[new_line])]

    assert len(local) == len(set(embed)) == 12 and len(full) == 80
    assert embed == sorted(embed)
    for a, h in product(BINARY, repeat=2):
        if determinant(h) == 1:
            assert set(apply(a, h, i) for i in embed) == set(embed)
    for line, a in full:
        assert any(determinant(a ^ v) == 0 for v in fibers[line])
    origins = [labels[line, 0] for line in lines]
    return apply, embed, origins


def verify_twisted(path, target_translation):
    apply, embed, origins = twisted_model()
    terms = json.loads(path.read_text())
    assert set(terms) == {"1", "2"}
    for target_line, cert in terms.items():
        total = Counter()
        for c, tag, a, h, i, j in cert:
            assert c in (1, 2, 3) and 0 <= a < 256 and 0 <= h < 256
            assert determinant(h) == 1 and multiply(h, h) == IDENTITY
            assert h != IDENTITY or determinant(a) == 0
            if target_translation == IDENTITY:
                assert a in BINARY and h in BINARY and 0 <= i < 12 and 0 <= j < 12
                i, j = embed[i], embed[j]
            assert 0 <= i < 80 and 0 <= j < 80
            for k, value in row(apply, a, h, tag, i, j).items():
                total[k] += c * value
        target = row(apply, target_translation, IDENTITY, "pair",
                     origins[0], origins[int(target_line)])
        assert {k: v % 4 for k, v in total.items() if v % 4} == target
        print(f"Verified {len(cert)} terms for translation {target_translation}, "
              f"origin pair (0, {target_line}) in the twisted action.")


if __name__ == "__main__":
    check(Path(__file__).with_name("local.json"))
    verify_twisted(Path(__file__).with_name("twisted-local.json"), IDENTITY)
    verify_twisted(Path(__file__).with_name("twisted-det2.json"), 66)
