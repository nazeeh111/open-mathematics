"""Independent enumeration using the dyadic words first."""

from math import gcd, isqrt, prod
from fractions import Fraction
from functools import lru_cache
from collections import Counter
from pathlib import Path

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")


def op(n):
    return n // (n & -n)


def norm(x):
    a, d = x
    return op(a * a + d * d)


def choices(odd_d, limit):
    d = odd_d
    while d * d < 2 * limit:
        for u in range(1, isqrt(2 * limit - d * d) + 1):
            if gcd(u, d) == 1 and u != d:
                p = op(u * u + d * d)
                if p <= limit:
                    yield ((u, d), p)
        d *= 2


def make_dyads(limit):
    ds = sorted((p, x) for x, p in choices(1, limit))

    def extend(word, t):
        yield t, word
        for p, x in ds:
            if t * p > limit:
                break
            yield from extend(word + (x,), t * p)

    return sorted(extend((), 1))


@lru_cache(100000)
def factors(n):
    assert n >= 1
    p = 3
    out = [1]
    while n > 1:
        if p * p > n:
            p = n
        if not n % p:
            orig = tuple(out)
            powp = 1
            while not n % p:
                n //= p
                powp *= p
                out.extend(f * powp for f in orig)
        p += 2
    return tuple(sorted(out))


def checks(seq):
    prev = 1
    bound_n, bound_d = 1, 1
    for u, d in seq:
        D = op(d)
        if u * bound_d > d * bound_n or prev % D:
            return False
        prev = prev * op(u * u + d * d) // D
        bound_n *= d * (d + u)
        bound_d *= u * u + d * d
    return True


def arms(k):
    H = 17 * 2 ** (k - 1)
    for t, ds in make_dyads(2 * H - 1):
        for cut in range(1, len(ds) + 1):
            prefix = ds[:cut]
            if not checks(prefix):
                continue
            for A in factors(prod(map(norm, prefix)))[1:]:
                for x, P in choices(A, H * A * A // t):
                    seq = prefix + (x,) + ds[cut:]
                    if checks(seq):
                        v = t * P // A
                        for B in factors(v)[1:]:
                            yield (v, A, B, seq)


def joins(k, stat):
    parts = sorted(arms(k), key=lambda p: Fraction(p[0], p[1]))
    stat["arms"] = len(parts)
    assert len(parts) == len(set(parts))
    for i, (w, D, C, t) in enumerate(parts):
        for j in range(i, len(parts)):
            v, A, B, s = parts[j]
            if w * v >= (85 << (k - 2)) * D * A:
                break
            stat["joins"] += 1
            if B < C:
                yield (v, A, B, s), (w, D, C, t)
            else:
                yield (w, D, C, t), (v, A, B, s)


@lru_cache(100000)
def inverted(B, N):
    if gcd(B, N) != 1:
        return ()
    d = B
    ret = []
    while d * d < 2 * N:
        for target in (N, N * 2):
            if target <= d * d:
                continue
            rem = target - d * d
            u = isqrt(rem)
            if u * u == rem and gcd(u, d) == 1:
                assert op(u * u + d * d) == N
                ret.append((u, d))
        d *= 2
    return tuple(ret)


def centers(N, L, b, C):
    # N=85 A D B C, L=(v/B) Q U. Write L=G l, N=G m, with (l,m)=1.
    # E divides L, and L divides N E, so E=l d for d|G.
    # S b R V = m l d^2, and (S,E)=1 => S|m.
    G = gcd(N, L)
    l, m = L // G, N // G
    if l * l >= 2 * m:
        return
    for d in factors(G):
        E = l * d
        if E == 1:
            continue
        if E * E >= 2 * m:
            break
        t = m * l * d * d
        if t % b:
            continue
        for S in reversed(factors(m)):
            if 2 * S <= E * E:
                break
            if gcd(S, E) > 1 or t % (b * S):
                continue
            RV = t // (b * S)
            if 2 * RV <= C * C:
                continue
            for x in inverted(E, S):
                yield x, RV


def allwords(k, stat):
    dyads = make_dyads(2 ** (k - 2) * 85 // 6)

    @lru_cache(1024)
    def cand(B, lim):
        return sorted((P, x) for x, P in choices(B, lim))

    seen = set()
    for (v, A, B, s), (w, D, C, t) in joins(k, stat):
        t = t[::-1]
        N = 85 * A * D * B * C
        a, b = v // B, w // C
        assert 2 ** (k - 2) * 85 * A * D // (v * w) <= 2 ** (k - 2) * 85 // 6
        cap = 2 ** (k - 3) * 85 * A * D * B * B // (v * w)
        for U, front in dyads:
            if U * B * B >= 2 * cap:
                break
            for Q, y in cand(B, cap // U):
                L = a * Q * U
                if k == 4:
                    if N % (b * L):
                        continue
                    mid = [((), N // (b * L))]
                else:
                    mid = (((x,), RV) for x, RV in centers(N, L, b, C))
                for ctr, RV in mid:
                    for V, back in [(1, ())] if k == 4 else dyads:
                        if V * C * C >= 2 * RV:
                            break
                        if RV % V:
                            continue
                        for z in inverted(C, RV // V):
                            word = s + (y,) + front + ctr + back + (z,) + t
                            assert sum(op(d) > 1 for u, d in word) == k and all(
                                u != d for u, d in word
                            )
                            key = min(word, word[::-1])
                            if key in seen:
                                continue
                            seen.add(key)
                            stat["lists"] += 1
                            yield key


def prime_div(n):
    p = 3
    while p * p <= n:
        if not n % p:
            yield p
            while not n % p:
                n //= p
        p += 2
    if n > 1:
        yield n


def pass_modp(word, p):
    # Squares record residues modulo sign, omitting 0 and 1.
    gap = None
    for u, d in word:
        if not d % p:
            assert gap is not None
            if None in gap:
                return True
            gap.append(None)
            continue
        v = (u * pow(d, -1, p)) ** 2 % p
        if v == p - 1:
            if gap is not None and None in gap and gap == gap[::-1]:
                return True
            gap = []
        elif gap is not None and v >= 2:
            gap.append(v)
    return False


def stats(word):
    f = prod(Fraction(d * d + u * u, d * d) for u, d in word)
    h = sum(2 * ((d & -d).bit_length() - 1) - int(d % 2 == u % 2 == 1) for u, d in word)
    assert f * Fraction(2) ** h == 85
    s = 1 + h + sum(u % 3 != 0 for u, d in word)
    assert s % 2 == 1
    return h, s - 1


def recheck(k):
    c = Counter()
    words = []
    for w in allwords(k, c):
        if not checks(w) or not checks(w[::-1]):
            continue
        c["two directions"] += 1
        h, s = stats(w)
        if s < 8:
            continue
        c["modulo three"] += 1
        if not all(
            pass_modp(w, p) for p in set(p for u, d in w for p in prime_div(op(d)))
        ):
            continue
        c["residues"] += 1
        wf = tuple(Fraction(u, d) for u, d in w)
        words.append((min(wf, wf[::-1]), h, s))
    print("Computed", k, c, flush=True)
    report = [
        "%s %d" % (t, c[t])
        for t in (
            "arms",
            "joins",
            "lists",
            "two directions",
            "modulo three",
            "residues",
        )
    ]
    report += [
        " ".join(map(str, (i, h, s, *word)))
        for i, (word, h, s) in enumerate(sorted(words))
    ]
    expected = (Path(__file__).resolve().parents[1] / f"lists{k}.txt").read_bytes()
    actual = ("\n".join(report) + "\n").encode()
    print(
        "byte match",
        k,
        expected == actual,
        "length",
        len(expected),
        len(actual),
        flush=True,
    )
    if expected != actual:
        a, b = set(expected.splitlines()), set(actual.splitlines())
        print("missing", sorted(a - b)[:8], "extra", sorted(b - a)[:8], flush=True)
    return actual == expected


if __name__ == "__main__":
    for k in (4, 5):
        if not recheck(k):
            raise AssertionError(f"list of length {k} differs")
