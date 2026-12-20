"""Replay the 82 and 164 sign contradictions by evaluating the original binary lags.

This script imports no selector or certificate solver. A set bit in x or y
means a minus sign. The TSV uses set bits for agreement instead.
"""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O")

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "length164" / "certified"


def reflect(n, x):
    return int(f"{x:0{n}b}"[::-1], 2)


def space(n, s, t):
    mask = (1 << n) - 1
    assert 0 < s < mask and 0 < t < mask
    assert s ^ reflect(n, s) == t ^ reflect(n, t) == mask
    # Take X=+1 on S. At the reflected positions X is negative
    # precisely for the reflections of S intersect T.
    x = reflect(n, s & t)
    y = x ^ mask ^ s
    assert (mask ^ x ^ reflect(n, y)) == t
    moves = [(1 << i) | (1 << (n-1-i)) for i in range(n//2)]
    return x, y, moves


def lag(n, x, y, k):
    assert 0 < k < n
    keep = (1 << (n-k)) - 1
    # The low n-k bits compare the positions i and i+k. No wrap.
    a = ((x ^ (x >> k)) & keep).bit_count()
    b = ((y ^ (y >> k)) & keep).bit_count()
    return 2*(n-k-a-b)


def samples(moves, radius):
    yield 0
    yield from moves
    if radius == 2:
        for u, v in combinations(moves, 2):
            yield u ^ v


def enforce16(n, x, y, moves):
    """Restrict the actual sign vectors one ordinary lag at a time."""
    for k in range(1, n):
        base = lag(n, x, y, k) % 16
        assert base in (0, 8)
        changing, same = [], []
        for v in moves:
            value = lag(n, x ^ v, y ^ v, k) % 16
            assert value in (0, 8)
            (same if value == base else changing).append(v)
        if not changing:
            assert base == 0
            continue
        u = changing.pop()
        moves = same + [u ^ v for v in changing]
        if base:
            x ^= u
            y ^= u
    return x, y, moves


def constant_lag(n, x, y, moves, k):
    # Group the 2(n-k) original signed products by their action
    # under all remaining generators. Equal actions add exactly.
    assert type(k) is int and 0 < k < n
    coeff = Counter()
    for i in range(n-k):
        action = tuple(((v >> i) ^ (v >> (i+k))) & 1 for v in moves)
        for row in (x, y):
            coeff[action] += 1-2*(((row >> i) ^ (row >> (i+k))) & 1)
    assert all(c == 0 for a, c in coeff.items() if any(a))
    value = coeff[(0,)*len(moves)]
    assert value == lag(n, x, y, k) != 0
    return value


def replay(n, s, t, kind, proof):
    x, y, moves = space(n, s, t)
    if kind == "exact" or kind == "mod8":
        x, y, moves = enforce16(n, x, y, moves)
    if kind == "exact":
        return constant_lag(n, x, y, moves, proof)
    assert kind in ("parity", "mod8")
    radius = 1 if kind == "parity" else 2
    modulus = 1 << (3+radius)
    selection = int(proof, 16)
    assert 0 < selection < 1 << n and selection % 2 == 0
    lags = [k for k in range(1, n) if selection >> k & 1]
    for z in samples(moves, radius):
        total = sum(lag(n, x ^ z, y ^ z, k) for k in lags)
        assert total % modulus == modulus//2
    return None


def check(n, suffix, expected):
    rows = (DATA / f"signs{suffix}.tsv").read_text().splitlines()
    proofs = (DATA / f"lags{suffix}.jsonl").read_text().splitlines()
    counts = Counter()
    pairs = set()
    for record, witness in zip(rows, proofs, strict=True):
        case, a, b, method = record.split("\t")
        s, t = int(a, 16), int(b, 16)
        assert s & t & 1 and (s, t) not in pairs
        pairs.add((s, t))
        proof = json.loads(witness)
        v = replay(n, s, t, method, proof)
        if v is not None:
            print(n, case, "constant original lag", proof, "value", v)
        counts[method] += 1
    assert counts == expected
    print(n, "verified", len(pairs), sorted(counts.items()))
    for method in expected:
        i = next(j for j, r in enumerate(rows) if r.split("\t")[3] == method)
        _, a, b, _ = rows[i].split("\t")
        try:
            # A certificate selecting no lags, or the invalid lag zero.
            replay(n, int(a, 16), int(b, 16), method, 0 if method == "exact" else "0x0")
        except AssertionError:
            continue
        raise AssertionError("invalid witness accepted")


def control():
    # All 16 possible joint flips of the four mirror pairs, in a genuine
    # length-eight example obtained by three applications of doubling.
    a, b = [1], [1]
    for _ in range(3):
        a, b = a+b, a+[-x for x in b]
    n = len(a)
    x, y = (sum(1 << i for i, t in enumerate(row) if t < 0) for row in (a, b))
    h = (1 << n) - 1
    s, t = h ^ x ^ y, h ^ x ^ reflect(n, y)
    a0, b0, moves = space(n, s, t)
    good = set()
    for j in range(1 << len(moves)):
        z = sum(u for i, u in enumerate(moves) if j >> i & 1)
        u, v = a0 ^ z, b0 ^ z
        assert h ^ u ^ v == s and h ^ u ^ reflect(n, v) == t
        f, g = ([1-2*((row >> i) & 1) for i in range(n)] for row in (u, v))
        vals = []
        for k in range(1, n):
            val = sum(f[i]*f[i+k] + g[i]*g[i+k] for i in range(n-k))
            assert val == lag(n, u, v, k)
            vals.append(val)
        if (u, v) == (x, y):
            assert all(t == 0 for t in vals)
        if all(t % 16 == 0 for t in vals):
            good.add((u, v))
    u, v, basis = enforce16(n, a0, b0, moves)
    lifted = {(u, v)}
    for z in basis:
        lifted |= {(f ^ z, g ^ z) for f, g in lifted}
    assert (x, y) in good and lifted == good
    print(n, "literal lags checked on all 16 sign choices")


if __name__ == "__main__":
    control()
    check(82, "82", {"parity": 68, "mod8": 8})
    check(164, "", {"parity": 2622, "mod8": 12, "exact": 1})
