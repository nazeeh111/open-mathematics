"""Direct tests of the six generator families. Run with python3 -B check_cores.py."""

from fractions import Fraction
from itertools import product
from math import comb

from profiles import _Cache, _Face, evaluate, learn, unions


def positions(mask):
    for i in range(mask.bit_length()):
        if mask >> i & 1:
            yield 1 << i


def common(rows, whole):
    result = whole
    for row in rows:
        result &= row
    return result


def root(f, n):
    """Freeze every prime, then compare the cores with their intersection definition."""
    full = (1 << n) - 1
    cache = _Cache(f, n, full+1, (n+1)*(full+1), {})
    for word in range(1 << n):
        cache.ask(word)
    face = _Face.freeze(cache)
    negative, positive, false_core, true_core = face.rows
    for i, ii, a, b, c, cc in face.weights:
        assert i == ii and c == cc and i == negative[a] & positive[b]
        assert true_core[c] == common(
            (p for p in positive.values() if p & negative[a] == i), full)
        assert false_core[c] == common(
            (q for q in negative.values() if q & positive[b] == i), full)
        assert i & true_core[c] and i & false_core[c]
    return face


def examine():
    count = records = restrictions = 0
    for n in range(5):
        for table in product((0, 1), repeat=1 << n):
            if any(table[x ^ i] > table[x] for x in range(len(table)) for i in positions(x)):
                continue
            count += 1
            face = root(table.__getitem__, n)
            records += len(face.weights)
            for bit in positions(face.free):
                for branch in (0, 1):
                    child = face.child(bit, branch, (), None)
                    restrictions += 1
                    assert all(set(side) == {r[4] for r in child.weights}
                               for side in child.rows[2:])
                    for i, _, a, b, c, _ in child.weights:
                        for sign, j in enumerate((a, b)):
                            core = child.rows[2+sign][c]
                            assert core == face.rows[2+sign][c] & ~bit
                            assert core & i and core & child.rows[sign][j] == core
    assert count == 199
    print(f"Cores: {count} tables, {records} records, {restrictions} child checks")


def blocks(m, w):
    """Require one all-one block and one more one somewhere else."""
    mask = (1 << w) - 1
    B = [mask << (j*w) for j in range(m)]
    n, whole = m*w, (1 << (m*w)) - 1

    def f(x):
        return int(x.bit_count() > w and any(x & b == b for b in B))

    top = root(f, n)
    neg, pos, _, cores = top.rows
    assert set(pos.values()) == {b | i for b in B for i in positions(whole ^ b)}
    complements = {whole ^ b for b in B}
    transversals = {sum(bits) for bits in product(*(positions(b) for b in B))}
    assert set(neg.values()) == complements | transversals
    for i, _, a, _, c, _ in top.weights:
        if neg[a] in transversals:
            assert cores[c] == B[(i.bit_length()-1)//w]
    assert len(unions(B)) == 2**m
    witnesses = {}
    for i, _, a, b, c, _ in top.weights:
        j, r = divmod(i.bit_length()-1, w)
        extra = (r + w//2) % w
        P = B[j] | 1 << (((j+1) % m)*w + extra)
        N = sum(1 << (k*w + (extra if k == (j+2) % m else r)) for k in range(m))
        if (P, N) == (pos[b], neg[a]):
            witnesses[i] = P, N, cores[c]
    assert len(witnesses) == n
    assert len(unions(p[2] for p in witnesses.values())) == 2**m
    for bit in positions(whole):
        assert sum(bool((p | q) & bit) for p, q, _ in witnesses.values()) == m+w

    # Every subcollection in any of the four old kinds contains at
    # least half as many members with private neighbors.
    for side in (0, 1):
        rows = [p[side] for p in witnesses.values()]
        cols = [sum(1 << j for j, row in enumerate(rows) if row & bit)
                for bit in positions(whole)]
        for generators in (rows, cols):
            # For each half, test the private neighbors on the entire half.
            # They stay private in every subcollection.
            names = list(witnesses) if generators is rows else list(positions(whole))
            for half in (0, 1):
                seen = [i for i, head in enumerate(names)
                        if (((head.bit_length()-1)//w % 2) if side == 0
                            else int((head.bit_length()-1)%w >= w//2)) == half]
                assert len(seen) == n//2
                for i in seen:
                    private = generators[i]
                    for j in seen:
                        if j != i:
                            private &= ~generators[j]
                    assert private
    s = w**m + (w**m-1)//(w-1) + m*(m-1)*(2*w-1)//2
    stats = {}
    tree = learn(f, n, s, Fraction(1, 8), stats=stats)
    assert all(evaluate(tree, x) == f(x) for x in range(1 << n))
    print(f"{m} by {w} blocks: {len(pos)} positive, {len(neg)} negative, "
          f"{len(top.weights)} records, {stats['queries']} calls, {1 << n} predictions")


def tournament(m, w):
    """Count the lower-bound witnesses on equal, odd majority blocks."""
    a = (w+1)//2
    r = m * comb(w, a) * a
    assert r == m * w * comb(w-1, a-1)
    assert comb(w, a) * (w+1) >= 1 << w
    # Lower estimate on the log cost per group among those hit with probability at least 1/16.
    loss = (16*(w+1)-1).bit_length()
    assert comb(w, a) >= 16 * (1 << (w-loss))
    assert w-loss >= w//2
    print(f"{m} groups of {w} bits: {r} records in the law, "
          f"maximum incidence {Fraction(2, m)}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    examine()
    blocks(4, 2)
    tournament(6, 37)
