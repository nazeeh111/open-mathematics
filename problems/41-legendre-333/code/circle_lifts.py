"""Certify all scalar partners and the forced symmetry at conductor 111.

Pass --replay to regenerate both lists of actual first words and to run
the two solvers on the remaining length-111 systems.  Without --replay,
verify the supplied arithmetic and reconstruct all terminal input rows.
"""

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from math import gcd, prod
from pathlib import Path
import json

import circle
import circle_trace
import circle_ideals as ideals
from four import corr
from three_partner import norm, prime, multiplicities, lift_root, kappa, CL, affine3
from separation import primality
from lift import project

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

SOURCE = Path(__file__).resolve().parents[1] / "evidence" / "circle-cases.json"
DIGEST = "3fdf33813d64b2bcedb7d3e7b99b3be3e545da16449f8bf94fe317575a355328"


def estimate(t, n, ff):
    if n <= 0:
        assert n < 0
        return 0, 0, "negative"
    if type(ff) == int:
        prime(ff)
        d = next(i for i in range(1, 37) if pow(ff, i, 37) == 1)
        f = d // gcd(d, 6)
        e = 0
        while n % ff == 0:
            e += 1
            n //= ff
        assert (
            d % 2 == 0
            and e % f == 0
            and (e % (2 * f) == f or any(u % 2 for u in multiplicities(t, ff, e, f)))
        )
        return 0, 0, "inert"
    ff = sorted(Counter(ff).items())
    assert prod(p**e for p, e in ff) == n
    a = 1
    dp = [1] + [0] * 36
    for p, e in ff:
        prime(p)
        d = next(i for i in range(1, 37) if pow(p, i, 37) == 1)
        f = d // gcd(d, 6)
        assert e % f == 0
        if d != 1:
            levels = multiplicities(t, p, e, f) if e > f else [1]
            assert sum(levels) * f == e
            if d % 2 == 0:
                if any(x % 2 for x in levels):
                    return 0, 0, "inert"
            else:
                b = prod(x + 1 for x in levels)
                dp = [x * b for x in dp]
                a *= b
        else:
            z = lift_root(p, e)
            m = p**e
            left = e
            for j in (1, 2, 4, 8, 16, 32):
                q = sum(y * pow(z, i * j, m) for i, y in enumerate(t)) % m
                g = sum(q % p**r == 0 for r in range(1, e + 1))
                if not g:
                    continue
                left -= g
                a *= g + 1
                for h0 in (1, 10, 26):
                    b = kappa(p) * pow(j * h0, 31, 37) % 37
                    dp = [sum(dp[(i - b * r) % 37] for r in range(g + 1)) for i in range(37)]
            assert left == 0
    return a, dp[0] - a, "split"


def scalar(x, entry):
    t = [(668 * (j == 0) - 55 - v) // 4 for j, v in enumerate(corr(x))]
    n = norm(t)
    data, A, B = entry
    fixed, other, tag = estimate(t, n, data)
    assert len(A) == fixed and len(B) == other
    words = []
    for row in A:
        assert len(row) == 13
        words.append([row[0]] + [row[1 + CL[i]] for i in range(1, 37)])
    words.extend(B)
    assert len(set(map(tuple, words))) == len(words)
    for i, v in enumerate(words):
        assert len(v) == 37 and all(type(k) is int and k % 2 for k in v)
        assert sum(v) == 1 and sum(i * x for i, x in enumerate(v)) % 37 == 0
        assert corr(v) == [37 + 4 * x for x in t]
        assert all(v[j] == v[j * 10 % 37] for j in range(37)) == (i < fixed)
    keep = [y for y in words if max(map(abs, y)) <= 9]
    return keep, tag


def obstruction(n, p, prove):
    if p == -1:
        assert n < 0
        return "negative"
    prove(p)
    assert n > 0 and n % p == 0 and gcd(p, 111) == 1
    assert any(pow(p, d, 111) == 110 for d in range(1, 37))
    h = {r % 111 for r in ideals.H}
    f = next(d for d in range(1, 37) if pow(p, d, 111) in h)
    m = 0
    while n % p == 0:
        n //= p
        m += 1
    assert m % (2 * f) == f
    return "conjugation"


def fixed(t, primes, ys, prove):
    n = ideals.norm(t)
    assert n == prod(primes) > 0
    for p in primes:
        prove(p)
    possible = []
    for y in ys:
        if all(y[i] == y[10 * i % 37] for i in range(37)):
            assert affine3(y) == [0]
            possible.append(y)
        else:
            assert not affine3(y)
    status = ideals.force(
        t, sorted(Counter(primes).items()), n % 3 != 0 and len(possible) == len(ys)
    )
    assert status in ("fixed", "c", "d", "e")
    return possible, status


def totals(a):
    # Translation of t puts the unique row sum prime to three first.
    T = [(-5, 3, 3), (13, -15, 3), (-5, -3, 9), (-5, -9, 15)]
    energy = sum(x * x for x in project(a, 3))
    (y,) = [u for u in T if sum(x * x for x in u) + energy == 446]
    return sorted({y, (y[0], y[2], y[1])})


def one_batch(j, batch, book, seen, usage, prove):
    A = circle_trace.domain(j)
    marks = [tuple(x[:3]) for x in batch]
    assert marks == sorted(set(marks))
    rows = []
    for entry in batch:
        words = entry[:3]
        assert all(v in full for v, (full, _) in zip(words, A))
        assert any(v not in old for v, (_, old) in zip(words, A))
        a = circle_trace.decode(words)
        if entry[3]:
            assert len(entry) == 4
            n = ideals.norm(ideals.target(project(a, 111)))
            usage[obstruction(n, entry[3], prove)] += 1
            continue
        idx, primes = entry[4:]
        x = project(a, 37)
        assert all(x[k] == x[k * 10 % 37] for k in range(37))
        if idx not in seen:
            assert 0 <= idx < len(book)
            seen[idx] = corr(x), scalar(x, book[idx])
        old, (ys, tag) = seen[idx]
        assert old == corr(x)
        if not ys:
            assert not primes
            usage["no margin"] += 1
            continue
        B = project(a, 111)
        possible, status = fixed(ideals.target(B), primes, ys, prove)
        usage[status] += 1
        m = 662 - sum(x * x for x in B)
        assert (m - 127) % 24 == 0
        if m < 127:
            usage["low energy"] += 1
            continue
        ts = totals(a)
        for y in sorted(possible):
            rev = y[:1] + y[:0:-1]
            assert rev in possible and y[0] in (-5, 1, 7)
            if rev < y:
                continue
            rows.append(str(len(rows)).encode() + circle.partner_input(B, [y], ts)[1:])
    return rows


def compare(inputs, left, right, counts, ranks):
    lhs = left.splitlines()
    rhs = right.splitlines()
    assert len(lhs) == len(rhs) == len(inputs)
    for i, (x, y) in enumerate(zip(lhs, rhs)):
        op, *q = x.split()
        op1, *p = y.split()
        assert op == op1 == b"tested"
        a = list(map(int, q))
        b = list(map(int, p))
        assert len(a) == 11 and len(b) == 10
        assert a[0] == i and a[:4] == b[:4]
        assert a[4] <= b[4] and a[5:-2] == b[5:-1] and a[-1] == b[-1] == 0
        if a[4] != b[4]:
            assert a[3] == 6
        ranks[tuple(a[2:4])] += 1
        for j, n in enumerate(a[4:]):
            counts[j] += n


def verify(replay=None, control=None, path=SOURCE):
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == DIGEST
    data = json.loads(raw)
    prove = primality(data["lucas"])
    for p in data["lucas"]:
        prove(int(p))
    seen = {}
    usage = Counter()
    allwords = data["words"]
    assert len(allwords) == 28 and sum(map(len, allwords)) == 29118
    if replay is not None:
        for j, L in circle_trace.search(replay, range(28)):
            assert [tuple(x[:3]) for x in allwords[j]] == L
    ranks = Counter()
    metrics = [0] * 7
    cases = 0
    for j, batch in enumerate(allwords):
        rows = one_batch(j, batch, data["partners"], seen, usage, prove)
        cases += len(rows)
        if replay is not None:
            f = replay.folder / f"circle-mixed-{j}.in"
            src = b"".join(rows)
            if not f.exists() or f.read_bytes() != src:
                f.write_bytes(src)
            values = [
                replay.job(
                    f"circle-mixed-{q}-{j}", [replay.compile(q)], stdin=f, err=None
                ).read_bytes()
                for q in ("circle_partner", "check_circle_partner")
            ]
            compare(rows, *values, metrics, ranks)
        if control is not None:
            control(j, rows, metrics, ranks)
        print("circle", j, len(seen), cases, flush=True)
    assert len(seen) == len(data["partners"]) == 20346 and cases == 3876
    print("obstructions", usage)
    assert usage == {
        "negative": 8,
        "conjugation": 6461,
        "no margin": 20468,
        "fixed": 1120,
        "c": 997,
        "d": 61,
        "e": 3,
    }
    if replay is not None or control is not None:
        print("ranks", ranks, "trials", metrics)
        assert ranks == {(6, 7): 3872, (6, 6): 4}
        assert metrics == [2823696, 686648016, 161807542, 13746851, 4237439, 0, 0]


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--replay", type=Path)
    opt = p.parse_args()
    if opt.replay:
        from replay import Replay

        verify(Replay(opt.replay))
    else:
        verify()
