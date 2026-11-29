"""Exact polynomial lift for a prescribed antipodal agreement fold, n=2p."""

from golay_support import inverse, product, remainder


def lift(p, fold):
    n = 2 * p
    j = (1 << n) - 1
    k = (1 << p) + 1
    k3 = product(k, (1 << (2 * p)) + 1)
    top = 1 << (n - 1)
    # Folded coefficient at i is 1+s_i+s_(p-1-i).
    assert fold == int(f"{fold:0{p}b}"[::-1], 2) and ((fold >> (p // 2)) & 1)
    lo = 1
    for i in range(p // 2):
        if ((lo >> i) & 1) ^ ((fold >> i) & 1) ^ 1:
            lo |= 1 << (p - 1 - i)
    s0 = lo | ((lo ^ fold) << p)
    inv = inverse(s0, j)
    if inv is None:
        return None
    t0 = remainder(inv << (n - 1), j)
    if not t0 & 1:
        t0 ^= j
    multiplier = remainder(product(inv, t0), j)

    def defect(s, t):
        return product(s, t) ^ product(j, s & t) ^ top

    r0 = remainder(defect(s0, t0), k3)
    pivots = {}
    columns = []
    kernel = []
    for i in range(1, p // 2 + 1):
        half = (1 << i) | (1 << (p - 1 - i))
        ds = half | (half << p)
        dt = remainder(product(ds, multiplier), j)
        if dt & 1:
            dt ^= j
        columns.append((ds, dt))
        col = r0 ^ remainder(defect(s0 ^ ds, t0 ^ dt), k3)
        comb = 1 << (i - 1)
        while col:
            index = col.bit_length() - 1
            if index not in pivots:
                pivots[index] = (col, comb)
                break
            a, b = pivots[index]
            col ^= a
            comb ^= b
        if not col:
            kernel.append(comb)
    comb = 0
    while r0:
        index = r0.bit_length() - 1
        if index not in pivots:
            return False, len(kernel)
        col, c = pivots[index]
        comb ^= c
        r0 ^= col
    return True, len(kernel), comb, kernel, s0, t0, columns


def parity_pairs(p, fold):
    """Yield all normalized selector pairs passing the complete parity identity."""
    solution = lift(p, fold)
    if not solution or not solution[0]:
        return
    _, _, combination, generators, s0, t0, columns = solution
    for index in range(1 << len(generators)):
        if index:
            combination ^= generators[(index & -index).bit_length() - 1]
        s, t = s0, t0
        choices = combination
        while choices:
            bit = choices & -choices
            ds, dt = columns[bit.bit_length() - 1]
            s ^= ds
            t ^= dt
            choices ^= bit
        j = (1 << (2 * p)) - 1
        if product(s, t) ^ product(j, s & t) == 1 << (2 * p - 1):
            yield s, t


def folded(p, seed):
    left = seed if p > 1 else 0
    reverse = int(format(left, f"0{p // 2}b")[::-1], 2)
    return left | (1 << (p // 2)) | (reverse << (p // 2 + 1))


def direct_small(p):
    """Reference using the full-coefficient inverse on each normalized selector."""
    from golay_support import masks, partition, star

    for s in masks(2 * p, p - 1):
        u = partition(s)
        if u is not None:
            v = s ^ u
            t = v | star(u, 2 * p)
            if not t & 1:
                t ^= (1 << (2 * p)) - 1
            yield s, t


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int, help="odd half-length, at least 3")
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--stop", type=int)
    parser.add_argument("--direct-check", action="store_true")
    args = parser.parse_args()
    p = args.p
    if p < 3 or p % 2 == 0:
        parser.error("half-length must be odd and at least 3")
    stop = 1 << (p // 2) if args.stop is None else args.stop
    if not 0 <= args.start <= stop <= 1 << (p // 2):
        parser.error("invalid fold interval")
    got = set()
    for seed in range(args.start, stop):
        for s, t in parity_pairs(p, folded(p, seed)):
            print(seed, hex(s), hex(t))
            got.add((s, t))
    if args.direct_check:
        if p > 15 or args.start or stop != 1 << (p // 2):
            parser.error("direct check requires all folds and half-length at most 15")
        assert got == set(direct_small(p))
        print(f"Direct check passed for {len(got)} normalized selector pairs")
