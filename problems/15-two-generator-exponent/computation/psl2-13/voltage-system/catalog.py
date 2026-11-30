"""Mixed-radix random access to a complete (very large) set of necessary rows."""

from pathlib import Path
import json
from oracle import (
    N,
    P,
    U,
    L,
    STAR,
    IDENTITY,
    multiply,
    det,
    number,
    sparse,
    unrank_point,
)


def digits(n, base, k):
    out = []
    for _ in range(k):
        n, r = divmod(n, base)
        out.append(r)
    if n:
        raise IndexError("integer outside digit range")
    return out


def known_module(name):
    f = Path(__file__).resolve().parents[1] / "output-modules" / "modules.json"
    dic = json.loads(f.read_text())
    if dic["field"] != P or "row" not in dic["convention"]:
        raise ValueError("unexpected module convention")
    from oracle import matrix_mul

    m = next((m for m in dic["modules"] if m["name"] == name), None)
    if m is None:
        raise ValueError(f"Unknown module {name}")

    def left(mat):
        # Column form of the right-action module converted by inversion.
        z = tuple(tuple(int(i == j) for j in range(len(mat))) for i in range(len(mat)))
        for _ in range(P - 1):
            z = matrix_mul(z, mat)
        return tuple(zip(*z))

    a, b = m["generators"]
    return {"upper": left(a), "lower": left(b)}


class Catalog:
    def __init__(self, D):
        self.D = D
        self.s13 = []
        for s in D.words:
            h = IDENTITY
            for _ in range(P):
                h = multiply(h, s)
            if h == IDENTITY:
                self.s13.append(s)
        assert len(self.s13) == 169
        self.rel = [{"type": "power", "i": i} for i in range(N)]
        self.rel.extend(
            {"type": "comm", "i": i, "j": j} for i in range(N) for j in range(i + 1, N)
        )
        self.rel.extend(
            {"type": "presentation", "index": i} for i in range(len(D.presentation))
        )
        self.rel.extend(
            {"type": "conjugate", "generator": t, "i": i}
            for t in (U, L)
            for i in range(N)
        )
        if D.star:
            self.rel.append({"type": "extra"})
        self.nq = len(self.s13) * P**N
        points = number(N, 13)
        self.radices = {
            "origin": [D.d, 2],
            "split": [D.d, len(D.presentation), points],
            "unit": [D.d, N, points],
            "bad": [D.d, self.nq, points],
            "norm": [D.d, len(self.rel), self.nq, points],
            "target": [D.d],
        }

    def size(self):
        from math import prod

        return {f: prod(rads) for f, rads in self.radices.items()}

    def unknown(self, index):
        if index < 0:
            raise IndexError("negative unknown index")
        generators = list(range(1, N + 1)) + ([STAR] if self.D.star else [])
        for family, deg in ((generators, 12), ((U, L), 13)):
            base = number(N, deg) * self.D.d
            if index < len(family) * base:
                gen, rest = divmod(index, base)
                monomial, component = divmod(rest, self.D.d)
                return {
                    "generator": family[gen],
                    "component": component,
                    "powers": sparse(unrank_point(monomial, deg)),
                }
            index -= len(family) * base
        raise IndexError("unknown index out of range")

    def request(self, family, index):
        if index < 0:
            raise IndexError("negative row index")
        parts = []
        for n in self.radices[family]:
            index, r = divmod(index, n)
            parts.append(r)
        if index:
            raise IndexError("family row index out of range")
        c = parts[0]
        if family == "target":
            return {"type": "target", "component": c}
        if family == "origin":
            return {"type": "origin", "component": c, "generator": (U, L)[parts[1]]}
        req = {"type": family, "component": c, "point_index": parts[-1]}
        if family == "split":
            req.update(type="presentation", index=parts[1])
        if family == "unit":
            req.update(i=parts[1])
        if family in ("norm", "bad"):
            qid = parts[-2]
            matrix, sidx = divmod(qid, len(self.s13))
            v = tuple(digits(matrix, P, N))
            s = self.s13[sidx]
            if s == IDENTITY and det(v):
                return {"type": "skip", "reason": "good translation"}
            req["q"] = {"v": sparse(v), "s": s}
        if family == "norm":
            req["relator"] = self.rel[parts[1]]
        return req
