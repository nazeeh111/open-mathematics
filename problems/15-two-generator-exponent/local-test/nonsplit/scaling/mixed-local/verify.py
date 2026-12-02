"""Independent signed-position collection and field-rank test on two order-eight cases."""

from collections import Counter
from pathlib import Path
import json
from search import Full, Local, bits, add, square_tensor, apply
from intrinsic import put


def positions(letters, n):
    counts = Counter()
    pairs = Counter()
    for k, t in enumerate(letters):
        j = abs(t)
        sgn = 1 if t > 0 else -1
        counts[j] += sgn
        for s in letters[:k]:
            i = abs(s)
            if i != j:
                pairs[min(i, j), max(i, j)] += (
                    (1 if s > 0 else -1) * sgn * (1 if i < j else -1)
                )
    lo = hi = 0
    for k, c in counts.items():
        if c & 1:
            lo |= 1 << (k - 1)
        if c & 2:
            hi |= 1 << (k - 1)
    for (i, j), c in pairs.items():
        ix = n + (j - 1) * (j - 2) // 2 + i - 1
        if c & 1:
            lo |= 1 << ix
        if c & 2:
            hi |= 1 << ix
    return lo, hi


def check(F, words):
    H = Local(F, words)
    n = H.n
    cols = [H.high(1 << j) for j in range(n * (n + 1) // 2)]
    low = {}
    wide = {}
    num = 0
    for val, src in H.seeds():
        word = H.word(src)
        end, letters = H.walk(0, word * 4)
        assert end == 0
        a, b = positions(letters, n)
        assert (a, b) == val
        # Apply the entrywise 0/1 lift of the high linear map modulo 4;
        # the low part vanishes by the norm relations in the global quotient.
        t = (0, 0)
        for i in bits(a):
            t = add(t, (cols[i], 0))
        for i in bits(b):
            t = add(t, (0, cols[i]))
        assert t[0] == 0
        put(low, a)
        put(wide, a | (t[1] << (len(cols))))
        num += 1
    assert len(low) == len(wide)
    print(
        "order",
        len(H.group),
        "rows",
        num,
        "local low rank",
        len(low),
        "augmented rank",
        len(wide),
    )


def witness(F, path):
    data = json.loads(path.read_text())
    counts = Counter()
    for c, w in data["terms"]:
        assert 1 <= c <= 3
        g = F.quotient(w)
        G = F.B.group
        from sylow import rank_two

        assert F.quotient(w * 4) == G[0] and (g[1] != 65 or not rank_two(g[0]))
        end, letters = F.B.traverse(0, w * 4)
        assert end == 0
        for n, t in enumerate(letters):
            j = abs(t)
            sign = 1 if t > 0 else -1
            counts[j,] += c * sign
            for s in letters[:n]:
                i = abs(s)
                if i != j:
                    counts[min(i, j), max(i, j)] += (
                        c * sign * (1 if s > 0 else -1) * (1 if i < j else -1)
                    )
    assert all(not v % 2 for v in counts.values())
    h = 0
    for key, val in counts.items():
        if val % 4 == 0:
            continue
        a = F.p[key[0] - 1]
        s = square_tensor(a)
        if len(key) == 2:
            b = F.p[key[1] - 1]
            s ^= square_tensor(a ^ b) ^ square_tensor(b)
        h ^= s
    residual = apply(F.gamma, h)
    assert residual and residual == int(data["image"], 16)
    print(
        "verified nonzero global residual for",
        len(data["terms"]),
        "actual bad fourth-power words",
    )


if __name__ == "__main__":
    F = Full()
    check(F, ("xaad", F.B.word_at(1500)))
    check(F, ("xaad", "daxdaddxdaxa"))
    f = Path(__file__).with_name("witness.json")
    if f.exists():
        witness(F, f)
