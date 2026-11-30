"""Evaluation-site and selected coefficient rows for the bounded voltage system."""

import argparse
from functools import cache
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from cohomology import IDENTITY, UPPER, LOWER, multiply, symmetric_tenth

P = 13
N = 121
U, L, STAR = 122, 123, 124
ZERO = (0,) * N
MATRIX_I = tuple(int(i // 11 == i % 11) for i in range(N))


def inverse(s):
    a, b, c, d = s
    return multiply(IDENTITY, (d, -b, -c, a))


def canon(s):
    if len(s) != 4 or (s[0] * s[3] - s[1] * s[2]) % P != 1:
        raise ValueError("SL2 representative required")
    return multiply(IDENTITY, tuple(x % P for x in s))


def matrix_mul(a, b):
    return tuple(
        tuple(sum(x * y for x, y in zip(r, c)) % P for c in zip(*b)) for r in a
    )


def matvec(a, x):
    return tuple(sum(i * j for i, j in zip(r, x)) % P for r in a)


def plus(x, y):
    return tuple((a + b) % P for a, b in zip(x, y))


def neg(x):
    return tuple(-a % P for a in x)


def rev(w):
    return tuple(-j for j in reversed(w))


@cache
def matrix(s):
    # symmetric_tenth uses right-action rows. Inverse transpose gives
    # coefficient columns of polynomials under the inverse substitution.
    return tuple(zip(*symmetric_tenth(inverse(s))))


def act(s, x):
    if s == IDENTITY:
        return x
    m = matrix(s)
    return tuple(z for k in range(0, N, 11) for z in matvec(m, x[k : k + 11]))


def read_point(v):
    x = [0] * N
    for j, c in v:
        if not 0 <= j < N:
            raise ValueError("matrix-entry index outside 0..120")
        x[j] = (x[j] + c) % P
    return tuple(x)


def sparse(x):
    return [[j, a] for j, a in enumerate(x) if a]


def det(x):
    a = [[x[11 * j + i] for j in range(11)] for i in range(11)]
    z = 1
    for j in range(11):
        i = next((k for k in range(j, 11) if a[k][j]), None)
        if i is None:
            return 0
        if i != j:
            a[i], a[j] = a[j], a[i]
            z = -z
        v = a[j][j]
        z = z * v % P
        for k in range(j + 1, 11):
            c = a[k][j] * pow(v, -1, P) % P
            for l in range(j, 11):
                a[k][l] = (a[k][l] - c * a[j][l]) % P
    return z


@cache
def number(n, k):
    if not n:
        return 1
    return sum(number(n - 1, k - i) for i in range(min(12, k) + 1))


def unrank_point(index, degree=13):
    if not 0 <= index < number(N, degree):
        raise ValueError("simplex index outside range")
    out = []
    for n in reversed(range(N)):
        for i in range(min(12, degree) + 1):
            count = number(n, degree - i)
            if index < count:
                out.append(i)
                degree -= i
                break
            index -= count
    return tuple(out)


class System:
    def __init__(self, modules=None, star=False):
        self.star = star
        modules = modules or {"upper": [[1]], "lower": [[1]]}
        a, b = (
            tuple(tuple(x % P for x in r) for r in modules[k])
            for k in ("upper", "lower")
        )
        self.d = len(a)
        if (
            not 1 <= self.d <= 12
            or len(b) != self.d
            or any(len(row) != self.d for row in a + b)
        ):
            raise ValueError(
                "two square matrices of a common dimension between 1 and 12 required"
            )
        unit = tuple(tuple(int(i == j) for j in range(self.d)) for i in range(self.d))
        self.D = {IDENTITY: unit}
        self.words = {IDENTITY: ()}
        G = [IDENTITY]
        for s in G:
            for tok, h, m in ((U, UPPER, a), (L, LOWER, b)):
                y = multiply(s, h)
                dmat = matrix_mul(self.D[s], m)
                if y not in self.D:
                    G.append(y)
                    self.D[y] = dmat
                    self.words[y] = self.words[s] + (tok,)
                elif self.D[y] != dmat:
                    raise ValueError("output matrices fail a PSL2(13) Cayley edge")
        assert len(G) == 1092
        pf = (
            Path(__file__).resolve().parents[1] / "output-modules" / "presentation.json"
        )
        raw = json.loads(pf.read_text())
        if raw["order"] != 1092 or raw["generators"] != [list(UPPER), list(LOWER)]:
            raise ValueError("presentation mismatch")
        self.presentation = [
            tuple((1 if a > 0 else -1) * (U if abs(a) == 1 else L) for a in w)
            for w in raw["relators"]
        ]
        assert all(self.quotient(w) == (ZERO, IDENTITY) for w in self.presentation)
        # UPPER and its powers represent the unique class of order-13 subgroups.
        s = IDENTITY
        norm = [[0] * self.d for _ in range(self.d)]
        for _ in range(P):
            for i, r in enumerate(self.D[s]):
                for j, x in enumerate(r):
                    norm[i][j] = (norm[i][j] + x) % P
            s = multiply(s, UPPER)
        if any(any(r) for r in norm):
            raise ValueError("output module fails the Sylow norm")

    @staticmethod
    def linear(t):
        h = UPPER if abs(t) == U else LOWER if abs(t) == L else IDENTITY
        return h if t > 0 else inverse(h)

    def move(self, t, x):
        if abs(t) in (U, L):
            return act(self.linear(t), x)
        if abs(t) == STAR and self.star:
            return plus(x, MATRIX_I if t > 0 else neg(MATRIX_I))
        if not 1 <= abs(t) <= N:
            raise ValueError("invalid word letter")
        i = abs(t) - 1
        return x[:i] + ((x[i] + (1 if t > 0 else -1)) % P,) + x[i + 1 :]

    @staticmethod
    def ordered(v):
        return tuple(i + 1 for i, x in enumerate(v) for _ in range(x))

    def quotient(self, w):
        v = ZERO
        s = IDENTITY
        for t in reversed(w):
            v = self.move(t, v)
            s = multiply(self.linear(t), s)
        return v, s

    def lift(self, q):
        v, s = q
        tw = (STAR,) if self.star and v == MATRIX_I else self.ordered(v)
        return tw + self.words[s]

    def qarg(self, raw):
        v = read_point(raw.get("v", []))
        s = raw.get("s", IDENTITY)
        if isinstance(s, str):
            choices = {
                "1": IDENTITY,
                "u": UPPER,
                "l": LOWER,
                "U": inverse(UPPER),
                "L": inverse(LOWER),
            }
            s = choices[s]
        return v, canon(s)

    @staticmethod
    def check_bad(q):
        v, s = q
        if s == IDENTITY and det(v):
            raise ValueError("invertible pure translation is good")
        h = IDENTITY
        a = ZERO
        for _ in range(P):
            a = plus(a, act(h, v))
            h = multiply(h, s)
        if h != IDENTITY or any(a):
            raise ValueError("bad law requires order dividing thirteen")

    @staticmethod
    def backwards(q, x):
        v, s = q
        return act(inverse(s), plus(x, neg(v)))

    def rel(self, desc):
        typ = desc["type"]
        if typ == "power":
            i = desc["i"]
            assert 0 <= i < N
            return (i + 1,) * P
        if typ == "comm":
            i, j = desc["i"], desc["j"]
            assert 0 <= i < j < N
            return -(i + 1), -(j + 1), i + 1, j + 1
        if typ == "presentation":
            i = desc["index"]
            assert 0 <= i < len(self.presentation)
            return self.presentation[i]
        if typ == "edge":
            h = self.qarg({"s": desc["s"]})[1]
            t = desc["generator"]
            assert t in (U, L)
            return self.words[h] + (t,) + rev(self.words[multiply(h, self.linear(t))])
        if typ == "conjugate":
            i = desc["i"]
            t = desc["generator"]
            assert 0 <= i < N and t in (U, L)
            im = act(self.linear(t), read_point([[i, 1]]))
            return (t, i + 1, -t) + rev(self.ordered(im))
        if typ == "extra" and self.star:
            return (STAR,) + rev(self.ordered(MATRIX_I))
        raise ValueError("invalid horizontal relator")

    def add_word(self, row, w, X, coord, out=IDENTITY):
        pref = out
        weights = []
        for t in w:
            new = multiply(pref, self.linear(t))
            sign = 1 if t > 0 else -1
            weights.append((sign, self.D[pref if t > 0 else new][coord]))
            pref = new
        for t, (sign, weight) in zip(reversed(w), reversed(weights)):
            y = self.move(t, X)
            key = (abs(t), X if t > 0 else y)
            old = row.get(key, (0,) * self.d)
            v = tuple((a + sign * b) % P for a, b in zip(old, weight))
            if any(v):
                row[key] = v
            else:
                row.pop(key, None)
            X = y
        return X

    def equation(self, req):
        X = (
            unrank_point(req["point_index"])
            if "point_index" in req
            else read_point(req.get("X", []))
        )
        c = req.get("component", 0)
        assert 0 <= c < self.d
        typ = req["type"]
        row = {}
        rhs = 0
        if typ == "origin":
            g = req["generator"]
            assert g in (U, L)
            row[g, ZERO] = tuple(int(k == c) for k in range(self.d))
            return row, 0
        if typ == "unit":
            w = self.rel({"type": "power", "i": req["i"]})
        elif typ == "split":
            w = self.rel({"type": "edge", "s": req["s"], "generator": req["generator"]})
        elif typ == "presentation":
            w = self.rel(req)
        elif typ == "bad":
            q = self.qarg(req["q"])
            self.check_bad(q)
            w = self.lift(q) * P
        elif typ == "target":
            if any(X):
                raise ValueError("target normalization is tested at zero")
            w = self.lift((MATRIX_I, IDENTITY)) * P
            rhs = 1
        elif typ == "norm":
            q = self.qarg(req["q"])
            self.check_bad(q)
            conj = self.qarg(req.get("conjugator", {}))
            w = self.rel(req["relator"])
            s = IDENTITY
            y = X
            assert self.quotient(w) == (ZERO, IDENTITY)
            for _ in range(P):
                z = self.backwards(conj, y)
                assert self.add_word(row, w, z, c, multiply(s, conj[1])) == z
                y = self.backwards(q, y)
                s = multiply(s, q[1])
            assert y == X and s == IDENTITY
            return row, 0
        elif typ == "word":
            w = tuple(req["word"])
        else:
            raise ValueError("unknown row type")
        if self.quotient(w) != (ZERO, IDENTITY):
            raise ValueError("word is not a horizontal loop")
        assert self.add_word(row, w, X, c) == X
        return row, rhs


def coefficient(row, unknown, d):
    g, j, exponents = unknown["generator"], unknown["component"], unknown["powers"]
    assert 0 <= j < d
    exp = dict(exponents)
    if (
        len(exp) != len(exponents)
        or any(not 0 <= i < N or not 1 <= a <= 12 for i, a in exp.items())
        or sum(exp.values()) > (13 if g in (U, L) else 12)
    ):
        raise ValueError("not a reduced allowed coefficient")
    out = 0
    for (k, x), v in row.items():
        if k != g:
            continue
        w = v[j]
        for i, a in exp.items():
            w = w * pow(x[i], a, P) % P
        out += w
    return out % P


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--module", type=Path, help="JSON with upper and lower left-action matrices"
    )
    parser.add_argument(
        "--identity-lift",
        action="store_true",
        help="give I a separate lift, including its presentation relator",
    )
    parser.add_argument(
        "--known-module", help="name in the verified output-modules/modules.json"
    )
    parser.add_argument(
        "--catalog",
        action="store_true",
        help="show indexed family sizes, unknown counts and target branch count",
    )
    args = parser.parse_args()
    from catalog import known_module, Catalog

    if args.known_module and args.module:
        parser.error("choose either a named module or a module file")
    data = (
        known_module(args.known_module)
        if args.known_module
        else json.loads(args.module.read_text())
        if args.module
        else None
    )
    system = System(data, args.identity_lift)
    cat = Catalog(system)
    if args.catalog:
        unknowns = system.d * (
            (N + int(args.identity_lift)) * number(N, 12) + 2 * number(N, 13)
        )
        print(
            json.dumps(
                {
                    "family_sizes": cat.size(),
                    "target_branches": system.d,
                    "unknowns": unknowns,
                    "relators": len(cat.rel),
                    "point_count": number(N, 13),
                }
            )
        )
        return
    for line in sys.stdin:
        req = json.loads(line)
        if req["type"] == "unknown":
            print(json.dumps(cat.unknown(req["index"])))
            continue
        if "unknown_index" in req:
            req["unknown"] = cat.unknown(req["unknown_index"])
        if req["type"] == "indexed":
            opts = req
            req = cat.request(req["family"], req["index"])
            if opts.get("spec"):
                print(json.dumps(req))
                continue
            if req["type"] == "skip":
                print(
                    json.dumps(
                        {"entry": 0, "rhs": 0}
                        if "unknown" in opts
                        else {"sites": [], "rhs": 0}
                    )
                )
                continue
            if "unknown" in opts:
                req["unknown"] = opts["unknown"]
        if req["type"] == "horizontal":
            w = (
                system.rel(req["relator"])
                if "relator" in req
                else system.lift(system.qarg(req["q"]))
            )
            v, s = system.quotient(w)
            ans = {"word": w, "v": sparse(v), "s": s}
        else:
            row, rhs = system.equation(req)
            if "unknown" in req:
                ans = {"entry": coefficient(row, req["unknown"], system.d), "rhs": rhs}
            else:
                ans = {
                    "sites": [[g, sparse(x), v] for (g, x), v in sorted(row.items())],
                    "rhs": rhs,
                }
        print(json.dumps(ans, separators=(",", ":")))


if __name__ == "__main__":
    main()
