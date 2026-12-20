"""Verify changes by direct ordinary distances in actual cyclic Latin squares."""
from collections import defaultdict
from random import Random
from baseline import half, make


def coefficient(x, s, N, n, rho):
    """The coefficient for a zero-sum change, written in the two time coordinates."""
    B = len(rho)
    e = n-N
    i = x % B

    def higher(h):
        return int(rho[(i+h) % B] > rho[i])

    if x < N//2:
        return (higher(-s)*(x < s) - higher(n-s)*(x < s-e)
                - int(x in (s-1, s-2, s-e)))
    j = N-1-x
    return (higher(s)*(j < s) - higher(s-n)*(j < s-e)
            - int(j in (s-1, s-e, s-e+1)))


def check(B, K, L, z, seed):
    b, N, n, e, F, rho, y, m, kept, Y, P, v, T, full, _, _ = \
        make(B, K, L, z, seed)
    gen = Random(seed+92)
    # Reorder actual ranks only within the high group of a fixed residue.
    positions = defaultdict(list)
    for x in range(N):
        if rho[x % B] >= y:
            positions[x % B, x < N//2, x % b < B].append(x)
    edited = full.copy()
    pairs = []
    for group in positions.values():
        order = gen.sample(group, len(group))
        for x, u in zip(group, order):
            edited[x] = full[u]
            pairs.append((x, full[u]-full[x]))
    assert sorted(edited) == list(range(n))
    assert sum(v for _, v in pairs) == 0

    counts = 0
    seen = set()
    for s in range(e+b, N//2):
        if s % b not in kept:
            continue
        assert {s-2, s-1, N-s, N-s+1} <= set(x for x, _ in pairs)
        c = lambda x: coefficient(x, s, N, n, rho)
        assert (c(s-1), c(N-s), c(s-2), c(N-s+1)) == (-1, -1, -1, 0)
        value = sum(c(x)*v for x, v in pairs)
        assert half(edited, s)-half(full, s) == value
        # Build the first and the s-th rows of the original square explicitly.
        # Invert both to find the actual column of each symbol.
        def invert(row):
            inverse = [None]*len(row)
            for a, b in enumerate(row):
                inverse[b] = a
            return inverse
        left = invert(edited)
        right = invert(edited[s:]+edited[:s])
        assert all(a != b for a, b in zip(left, right))
        assert sum(abs(i-j) for i, j in zip(invert(left), invert(right))) == 2*half(edited, s)
        seen.add(value)
        counts += 1
    assert len(seen) >= 2
    return counts


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    print("nonvacuous response checks", sum(check(37, 23, 5, z, 300+z)
          for z in (0, 1, 5, 15, 24, 73)))
