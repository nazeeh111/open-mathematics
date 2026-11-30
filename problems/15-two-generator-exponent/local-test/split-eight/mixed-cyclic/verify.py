"""Independently collect the mixed-cyclic expressions, including the signed colors."""

from collections import Counter
from functools import lru_cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = spec_from_file_location("line_verifier", HERE.parent / "lines80" / "verify.py")
line_verifier = module_from_spec(spec)
spec.loader.exec_module(line_verifier)
reference = line_verifier.reference
I = reference.IDENTITY


def action(kind):
    entry, mul, det = reference.entries, reference.multiply, reference.determinant
    complement = [h for h in range(256) if det(h) == 1]
    signs = {}
    if kind == 0:
        apply, _, points = line_verifier.twisted_model()
        origins = [16 + j for j in points]
        size = 96
    else:
        if kind == 5:
            lines, apply_line = line_verifier.canonical_model(False)
            palette = [line for line, a, b in lines if a == b == 0]
            for h, i in product(complement, range(5)):
                color = apply_line(0, h, (palette[i], 0, 0))[0]
                signs[h, i] = palette.index(color), 1
        else:
            p = [I]
            for _ in range(4):
                p.append(mul(p[-1], 22))
            assert len(set(p)) == 5 and mul(p[-1], 22) == I
            normalize = {h for h in complement if
                         {mul(h, u) for u in p} == {mul(u, h) for u in p}}
            assert len(normalize) == 10
            assert {mul(h, k) for h, k in product(normalize, repeat=2)} == normalize
            palette = []
            colors = {}
            for rep in (I, *complement):
                if rep in colors:
                    continue
                i = len(palette)
                palette.append(rep)
                for g in normalize:
                    colors[mul(rep, g)] = i, (-1 if kind == 7 and g not in p else 1)
            assert len(palette) == 6 and len(colors) == 60
            for h, i in product(complement, range(6)):
                signs[h, i] = colors[mul(h, palette[i])]
            for h, k, i in product(complement, complement, range(6)):
                j, a = signs[k, i]
                t, b = signs[h, j]
                assert signs[mul(h, k), i] == (t, a * b)
        origins = [16 + 16 * i for i in range(len(palette))]
        size = 16 + 16 * len(palette)

    def column(a, j):
        e = entry(a)
        return e[j] | (e[j + 2] << 2)

    @lru_cache(maxsize=None)
    def change(a, h, i):
        if i < 16:
            mat = line_verifier.column_matrix(line_verifier.vector(i), (0, 0))
            return column(mul(h, mat) ^ a, 0), 1
        if kind == 0:
            return 16 + apply(a, h, i - 16), 1
        color, v = divmod(i - 16, 16)
        j, sign = signs[h, color]
        mat = line_verifier.column_matrix((0, 0), line_verifier.vector(v))
        return 16 + j * 16 + column(mul(h, mat) ^ a, 1), sign

    return change, origins, size


def law(apply, a, h, tag, i, j):
    word = {
        "one": [(i, 1)],
        "two": [(i, 1), (i, 1)],
        "pair": [(i, 1), (j, 1)],
        "comm": [(i, -1), (j, -1), (i, 1), (j, 1)],
        "shear": [(i, 1)],
    }[tag]
    expanded = []
    for _ in range(4):
        expanded.extend(word)
        word = [(v, s * t) for k, s in word for v, t in (apply(a, h, k),)]
    collected = reference.collect(expanded)
    if tag == "shear":
        return {(min(k, j), max(k, j)): 2 for (k, l), c in collected.items()
                if k == l and k != j and c & 1}
    return collected


def verify(kind):
    apply, origins, size = action(kind)
    shifts = (I, 66) if kind == 0 else (I,)
    colors = []
    visited = set()
    for i, p in enumerate(origins):
        if p not in visited:
            q = apply(0, 194, p)[0]
            visited.update((p, q, apply(0, 194, q)[0]))
            colors.append(i)
    certificates = json.loads((HERE / f"model-{kind}.json").read_text())
    expected = {f"{a}:{i}" for a, i in product(shifts, colors)}
    assert set(certificates) == expected
    for key, cert in certificates.items():
        a, i = map(int, key.split(":"))
        t = law(apply, a, I, "pair", 0, origins[i])
        total = Counter()
        for coefficient, tag, a, h, j, k in cert:
            assert coefficient in (1, 2, 3) and 0 <= a < 256 and 0 <= h < 256
            assert reference.determinant(h) == 1 and reference.multiply(h, h) == I
            assert h != I or reference.determinant(a) == 0
            assert 0 <= j < size and 0 <= k < size
            for coordinate, value in law(apply, a, h, tag, j, k).items():
                total[coordinate] += coefficient * value
        assert t and {k: value % 4 for k, value in total.items() if value % 4} == t
        print(f"Model {kind}, target {key}: verified {len(cert)} terms.")


if __name__ == "__main__":
    for kind in (5, 6, 0, 7):
        verify(kind)
