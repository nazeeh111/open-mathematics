"""Recheck the finite arithmetic of the pinned AJT matrix proof.

Run python3 -I -B independent.py from the formal directory. Read only
the eight versioned Lean inputs. The SHA-256 digests pin the exact
source syntax used by the parser. No certificate generator is imported.

This checks those data against an independent implementation of the claimed
bounds. Lean must still verify the interpretation of the data and all proof
steps that connect the finite checks to the theorem.
"""

import hashlib
import json
import re
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
HASHES = {
    "Generic/At11.lean": "cecf0c0d1e9cdba1914009de90143ae3005c1c0c32e3da3f563a59fddf878dc9",
    "Generic/At13.lean": "c0795f09ad01516c8c7d3e584f85d06d345827a88bedefaf04f160e199ac33ab",
    "Generic/At17.lean": "b1e4443a734263f10857252e330e476a9519b4d3d9790d066c85a7fd14cd0873",
    "MatrixWeights/Data19.lean": "91381b3b1b76da7c2310ad1d617d32dfd0d1afae0ca00ac9fbdca720f56d91ed",
    "MatrixWeights/Data23.lean": "abcc09d77635c324ec021236fbb01ff5c1a9286210035cfe91ab084d808deaac",
    "MatrixWeights/Data29.lean": "667e6b08dff51b07620e560a726c365dc4344ecc38dd680ab53f3cc6ef005f3d",
    "MatrixWeights/Data31.lean": "7ec075e33141c7ff7295f89582fd7b54a8556f766c4f20648d6947cec90db21c",
    "MatrixWeights/Alphabets.lean": "f7a05cd3f33b76d49d62f9048b7fd7c3fc630006fbb82ba0c4dbe54629962304",
}


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def member(name):
    raw = (HERE / name).read_bytes()
    require(
        hashlib.sha256(raw).hexdigest() == HASHES[name],
        f"{name} differs from reviewed file",
    )
    return raw.decode("utf-8")


def lists(source):
    # The pinned modules spell out integers and lists, with no Lean terms inside.
    return [json.loads(s) for s in re.findall(r"(\[[\d\s,\[\]\-]*\]) : List ", source)]


def distance(x, p):
    return min(x % p, -x % p)


def traces(p, source):
    """Verify root bracketing and the scaled trace enclosures for C_0 through C_h."""
    h = p // 2
    q = int(re.search(r"def den : ℤ := (\d+)", source)[1])
    a = int(re.search(r"def (?:left|base) : ℤ := (\d+)", source)[1])
    c, e, *data = lists(source)

    def difference(x):
        u, v = 2, x
        for _ in range(h):
            u, v = v, x * v - q * q * u
        return v - q * u

    require(q > 0 and 0 <= a < a + 1 < 2 * q, f"p={p} root range")
    require(difference(a) > 0 > difference(a + 1), f"p={p} root signs")
    require(len(c) == len(e) == h + 1, f"p={p} table sizes")
    require(c[:2] == [2 * q, a] and e[:2] == [0, 1], f"p={p} initial data")
    for k in range(2, h + 1):
        discrepancy = abs(a * c[k - 1] - q * (c[k] + c[k - 2]))
        bound = q * (2 * e[k - 1] + e[k - 2]) + abs(c[k - 1]) + discrepancy
        require(bound <= q * e[k], f"p={p} trace error at {k}")
    return q, c, e, data


def times(s, cell):
    mid, rad = cell
    return s * mid, abs(s) * rad


def enclosure(row, vec):
    """Enclose a dot product. Endpoints retain the factor 2q."""
    require(len(row) == len(vec), "wrong vector length")
    cells = [times(w, cell) for cell, w in zip(row, vec)]
    mid = sum(m for m, _ in cells)
    rad = sum(r for _, r in cells)
    return mid - rad, mid + rad


def local_matrices(p, b, q, c, e, labels, u):
    """Construct the equations M and inequality tests T from the directions."""

    def wave(x):
        k = distance(x, p)
        return c[k], e[k]

    n = len(labels)
    T = [[(2 * q * (i == j), 0) for j in range(n)] for i in range(n)]
    if p != 11:
        require(u[:2] == [[1, 0], [0, 1]], f"p={p} b={b} anchors")
        M = [
            [times(v[i] * v[j], wave(b * a + t)) for a, v in zip(labels, u)]
            for i, j in ((0, 0), (0, 1), (1, 1))
            for t in (0, 1)
        ]
    else:

        def odd(x):
            m1, r1 = wave(x - 1)
            m2, r2 = wave(x + 1)
            return m1 - m2, r1 + r2

        M = [[wave(a * b) for a in labels]]
        for i in range(3):
            M.append([times(v[i], odd(b * a)) for a, v in zip(labels, u)])
            # All four signs give strict diagonal dominance in this row.
            for sign, other in product((-1, 1), repeat=2):
                row = []
                for a, v in zip(labels, u):
                    factor = -v[i] * (
                        v[i] + sign * v[(i + 1) % 3] + other * v[(i + 2) % 3]
                    )
                    row.append(times(factor, wave(b * a)))
                T.append(row)
    return M, T


def local_checks(p, source):
    q, c, e, data = traces(p, source)
    h = p // 2
    labels = [1, 2, 3, 4, 5] if p == 11 else data.pop(0)
    n = len(labels)
    r = 4 if p == 11 else 6
    slots, dim = (13 if p == 11 else n) * (1024 + h), (4 if p == 11 else 2) * 1024
    require(slots**2 < p * dim**2, f"p={p} frame size")
    require(len(data) == 3 * h, f"p={p} incomplete witnesses")
    scale, tol, low, high = 10**30, 10**9, 10**19, 10**36
    require(
        2 * r * tol < scale and 2 * r * tol * high <= scale * low, "correction bound"
    )
    count = 0
    for b in range(1, h + 1):
        where = f"p={p} b={b}"
        u, w, N = data[3 * (b - 1) : 3 * b]
        require(len(u) == len(w) == n and len(N) == r, where + " dimensions")
        M, T = local_matrices(p, b, q, c, e, labels, u)
        require(
            len(M) == r and len(T) == (17 if p == 11 else n), where + " test counts"
        )
        for i, row in enumerate(M):
            for j, v in enumerate(N + [w]):
                start, end = enclosure(row, v)
                target = 2 * q * scale * (i == j)
                require(
                    target - 2 * q * tol <= start <= end <= target + 2 * q * tol,
                    where + f" residual ({i},{j})",
                )
                count += 1
        for i, row in enumerate(T):
            require(
                enclosure(row, w)[0] > 2 * q * low, where + f" strict inequality {i}"
            )
            count += 1
            for j, v in enumerate(N):
                start, end = enclosure(row, v)
                require(
                    -2 * q * high <= start <= end <= 2 * q * high,
                    where + f" test ({i},{j})",
                )
                count += 1
    return {"p": p, "slots": slots, "dim": dim, "systems": h, "enclosures": count}


def block_checks(p, source):
    _, c, e, data = traces(p, source)
    h = p // 2
    geometry = re.search(r"def G : Geometry (\d+) (\d+) (\d+) (\d+) where", source)
    field, s, m, d = map(int, geometry.groups())
    k = int(re.search(r"G.dualTest dual \(?(-?\d+)", source)[1])
    singles, planes, v, f, g, dv, df, dg, *rows = data
    dirs, dual = v + f + g, dv + df + dg
    slots = s + 2 * m
    require(field == p and slots**2 < p * d**2, f"p={p} frame size")
    require(
        [len(x) for x in data[:8]] == [s, m, s, m, m, s, m, m], f"p={p} geometry sizes"
    )
    require(k != 0 and len(rows) == 4 * h, f"p={p} dual scale or table size")
    for i, j in product(range(d), repeat=2):
        entry = sum(x[i] * y[j] for x, y in zip(dual, dirs))
        require(entry == k * (i == j), f"p={p} dual ({i},{j})")
    labels = singles + 3 * planes
    trace_row = [(c[distance(x, p)], e[distance(x, p)]) for x in range(p)]
    count = 0
    for b in range(1, h + 1):
        where = f"p={p} b={b}"
        parts = rows[4 * (b - 1) : 4 * b]
        require([len(part) for part in parts] == [s, m, m, m], where + " block sizes")
        half = [row for part in parts for row in part]
        require(all(len(row) == h + 1 for row in half), where + " coefficient lengths")
        full = [[row[distance(x, p)] for x in range(p)] for row in half]
        bounds = [enclosure(trace_row, row) for row in full]
        require(all(lo > 0 for lo, _ in bounds[:slots]), where + " diagonal positivity")
        for a in range(m):
            x, y = bounds[s + a][0], bounds[s + m + a][0]
            t = max(map(abs, bounds[slots + a]))
            require(t * t < x * y, where + f" positive determinant {a}")
        # Check every ordered pair and both signs, including symmetry partners.
        for i, j in product(range(d), repeat=2):
            weights = [v[i] * v[j] for v in dirs]
            weights += [u[i] * v[j] + u[j] * v[i] for u, v in zip(f, g)]
            for freq, t in product((b, -b), range(p)):
                val = sum(
                    w * row[(t - freq * label) % p]
                    for w, row, label in zip(weights, full, labels)
                )
                require(val == 0, where + f" convolution ({i},{j},{freq},{t})")
                count += 1
    return {
        "p": p,
        "slots": slots,
        "dim": d,
        "lines": s * h,
        "planes": m * h,
        "convolutions": count,
    }


def scalar_checks(source):
    sets = re.findall(r"refine ⟨\{(0,[\d,]+)\},\?_", source)
    require(len(sets) == 4, "expected four explicit scalar sets")
    results = []
    for p, raw in zip((37, 41, 43, 47), sets):
        A = set(map(int, raw.split(",")))
        require(len(A) == 6 and len(A) ** 2 < p, f"p={p} scalar size")
        count = 0
        for b, x in product(range(1, p), range(p)):
            require(any((a * b - x) % p > p // 2 for a in A), f"p={p} escape ({b},{x})")
            count += 1
        results.append({"p": p, "escapes": count})
    return results


def main():
    sources = {name: member(name) for name in HASHES}
    results = [local_checks(p, sources[f"Generic/At{p}.lean"]) for p in (11, 13, 17)]
    results += [
        block_checks(p, sources[f"MatrixWeights/Data{p}.lean"])
        for p in (19, 23, 29, 31)
    ]
    results += scalar_checks(sources["MatrixWeights/Alphabets.lean"])
    totals = {
        name: sum(row.get(name, 0) for row in results)
        for name in (
            "systems",
            "enclosures",
            "lines",
            "planes",
            "convolutions",
            "escapes",
        )
    }
    require(
        list(totals.values()) == [19, 1855, 214, 223, 18660, 6940],
        "unexpected coverage",
    )
    print(json.dumps({"results": results, "totals": totals}, indent=2))


if __name__ == "__main__":
    main()
