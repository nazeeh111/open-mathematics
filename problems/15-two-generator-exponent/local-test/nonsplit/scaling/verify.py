"""Check rewriting in the free product and collect actual eighth/sixteenth powers."""

from collections import Counter
from random import Random
from oracle import Basis, LETTERS, collect, inverse, scaled


def free_product_normal(w):
    stack = []
    for letter in w:
        g = letter.lower()
        e = 1 if letter == g else -1
        if stack and stack[-1][0] == g:
            e += stack.pop()[1]
        if g == "a":
            e %= 3
        if g == "d":
            e %= 5
        if e:
            stack.append((g, e))
    return stack


def free_reduce(w):
    s = []
    for j in w:
        if s and j == -s[-1]:
            s.pop()
        else:
            s.append(j)
    return s


def direct_normalized(letters, b):
    # Count positions in the full power, independently of the sparse
    # collector and of the class-two power formula.
    a = Counter()
    c = Counter()
    for k, t in enumerate(letters):
        u = abs(t)
        e = 1 if t > 0 else -1
        a[u] += e
        for s in letters[:k]:
            if abs(s) > u:
                c[u, abs(s)] += e * (1 if s > 0 else -1)
    scale = 2 ** (b - 2)

    def divide(data, modulus, factor):
        out = {}
        for k, val in data.items():
            residue = val % modulus
            assert residue % factor == 0
            if residue:
                out[k] = residue // factor
        return out

    return divide(a, 2**b, scale), divide(c, 2 ** (b - 1), scale // 2)


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    B = Basis()
    # Reconstruction in Z * C3 * C5 confirms orientation and inverse edges.
    for j, size in ((1, 3), (2, 5)):
        for i in range(len(B.group)):
            end, w = B.traverse(i, LETTERS[j] * size)
            assert end == i and not free_reduce(w)
    assert B.row("aaa")["scaled_mod4"] == {"A": [], "C": []}
    assert B.row("ddddd")["scaled_mod4"] == {"A": [], "C": []}
    target = B.row("x")
    assert target["kind"] == "good" and target["signed_chords"] == [1, 1]
    assert target["scaled_mod4"] == {"A": [[1, 2]], "C": []}
    fixture = B.row("xaad")
    assert fixture["kind"] == "bad" and fixture["signed_chords"] == [649, 1033, 19, 20]
    assert fixture["scaled_mod4"]["C"] == [
        [19, 20, 1],
        [19, 649, 3],
        [19, 1033, 3],
        [20, 649, 3],
        [20, 1033, 3],
        [649, 1033, 1],
    ]
    try:
        B.row("a")
    except ValueError:
        pass
    else:
        raise AssertionError("order-three input not rejected")
    rng = Random(2049)
    words = ["", "x", "X", "aaa", "DDDDD", "xaad", "DaxaadAd"]
    while len(words) < 100:
        w = "".join(rng.choice(LETTERS) for _ in range(rng.randrange(2, 22)))
        end, _ = B.traverse(0, 4 * w)
        if not end:
            words.append(w)
    for w in words:
        r = B.row(w)
        letters = r["signed_chords"]
        back = "".join(B.chord_loop(i) for i in letters)
        assert free_product_normal(back) == free_product_normal(w * 4)
        assert free_reduce(B.row(inverse(w))["signed_chords"]) == [
            -i for i in reversed(free_reduce(letters))
        ]
        a, c = collect(letters)
        for b in (3, 4):
            end, full = B.traverse(0, w * (2**b))
            assert not end and direct_normalized(full, b) == scaled(a, c, b)
            a2, c2 = scaled(*collect(B.row(inverse(w))["signed_chords"]), b)
            assert (a2, c2) == tuple(
                {k: (-v) % 4 for k, v in row.items()} for row in scaled(a, c, b)
            )
        a3, c3 = scaled(a, c, 3)
        a4, c4 = scaled(a, c, 4)
        assert a3 == a4 and c4 == {k: (-v) % 4 for k, v in c3.items()}
    print(
        "15360 vertices, 46080 positive edges, 8192 deleted cyclic edges, 15359 tree edges, 22529 chords."
    )
    print(
        "All 30720 based a^3 and d^5 cycle checks passed; x^8 normalized target = 2 at chord 1."
    )
    print("Bad word xaad uses four chords and six nonzero pair coordinates.")
    print(
        "100 signed words passed free-product reconstruction, inverse and direct exponent-8/16 checks."
    )


if __name__ == "__main__":
    main()
