"""Necessary parity search for length 116. Python ≥3.10."""

from collections import Counter
from sign_lift import solve


def selectors():
    """Representatives with first entry selected, in the two third-power families."""
    full = 2**29 - 1
    odd = sum(1 << i for i in range(1, 29, 2))
    for kind in (0, 1):
        fold = odd if kind else 0
        for seed in range(1, 2**15, 2):
            a = seed
            for i in range(14):
                a |= (((seed ^ fold) >> i) & 1) << (28 - i)
            b = a ^ (fold if kind else full)
            half = a | (b << 29)
            yield kind, half | ((half ^ ((1 << 58) - 1 if kind else 0)) << 58)


def parity_space(s, n):
    """A particular subpartition and a basis for all parity-feasible subpartitions."""
    basis = {}

    def add(mask, rhs):
        while mask:
            p = mask.bit_length() - 1
            old = basis.get(p)
            if old is None:
                basis[p] = (mask, rhs)
                return True
            mask ^= old[0]
            rhs ^= old[1]
        return rhs == 0

    add(s & -s, 0)  # exchange both parts of the partition
    for k in range(1, n):
        starts = s & (s >> k)
        if not add(starts ^ (starts << k), starts.bit_count() % 2):
            return None

    def extend(bits, affine):
        for p, (mask, rhs) in sorted(basis.items()):
            if ((bits & mask).bit_count() % 2) ^ (rhs if affine else 0):
                bits |= 1 << p
        return bits

    return extend(0, True), [
        extend(1 << p, False) for p in range(n) if (s >> p) & 1 and p not in basis
    ]


def regular_masks(n):
    result = set()
    for r in range(1, n // 2 + 1):
        if n % (2 * r) == 0:
            bits = sum(1 << i for i in range(n) if (i // r) % 2 == 0)
            result.update([bits, ((1 << n) - 1) ^ bits])
    return result


def search():
    hist = Counter()
    regular = regular_masks(116)
    for kind, s in selectors():
        hist[kind, "templates"] += 1
        if s in regular:
            hist[kind, "regular S"] += 1
            continue
        space = parity_space(s, 116)
        if space is None:
            hist[kind, "no partition"] += 1
            continue
        u, generators = space
        hist[kind, "selectors admitting partitions"] += 1
        for j in range(1 << len(generators)):
            if j:
                u ^= generators[(j & -j).bit_length() - 1]
            v = s ^ u
            t = v | int(f"{u:0116b}"[::-1], 2)
            if t in regular:
                hist[kind, "regular T"] += 1
                continue
            positions = lambda b: [i for i in range(116) if (b >> i) & 1]
            result = solve(116, positions(u), positions(v), max_dimension=22)
            hist[kind, result["status"], result["dimension"]] += 1
            if result["status"] != "unsat":
                print("survivor", kind, hex(s), hex(u), result, flush=True)
    for key, count in sorted(hist.items(), key=lambda x: str(x[0])):
        print(*key, count)


if __name__ == "__main__":
    search()
