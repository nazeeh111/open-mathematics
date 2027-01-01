"""Exact finite checks of the masking and pin deletion arguments."""

from functools import lru_cache
from itertools import product


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def subsets(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            return
        sub = (sub - 1) & mask


def tables(n):
    """All Boolean targets through three bits and all increasing four-bit targets."""
    for m in range(1 << (1 << n)):
        values = tuple((m >> x) & 1 for x in range(1 << n))
        if n < 4 or all(
            values[x] <= values[x | (1 << i)]
            for x in range(1 << n) for i in range(n)
        ):
            yield values


def faces(values):
    size = len(values)
    all_bits = size - 1

    @lru_cache(None)
    def influence(mask, answer, bit):
        return sum(
            values[(x & ~mask) | answer] != values[((x ^ bit) & ~mask) | answer]
            for x in range(size)
        )

    @lru_cache(None)
    def path(mask, answer, word):
        # A fixed tree reading relevant variables in order on the given face.
        for bit in bits(all_bits ^ mask):
            if influence(mask, answer, bit):
                return bit | path(mask | bit, answer | (word & bit), word)
        return 0

    @lru_cache(None)
    def counts(mask, answer):
        return {
            bit: sum(bool(path(mask, answer, x) & bit) for x in range(size))
            for bit in bits(all_bits)
        }

    @lru_cache(None)
    def witness(mask, answer, bit):
        for x in range(size):
            if values[(x & ~mask) | answer] != values[((x ^ bit) & ~mask) | answer]:
                return path(mask, answer, x) | path(mask, answer, x ^ bit)
        raise AssertionError("Missing changing edge")

    def check_reduced(mask, answer, approximate):
        # mask and answer describe the already reduced face A. Each subset
        # of its pins can serve as U. This tests arbitrary interleavings.
        unknown_cases = recovered = with_extras = 0
        for unknown in subsets(mask):
            unknown_cases += 1
            old = {}
            price = counts(mask, answer).copy()
            avoid = sum(
                i for i in bits(all_bits ^ mask) if influence(mask, answer, i)
            )
            for i in bits(unknown):
                old[i] = influence(mask ^ i, answer & ~i, i)
                assert old[i] > 0
                avoid |= witness(mask ^ i, answer & ~i, i) & ~mask
                for b in (0, i):
                    prob = counts(mask, (answer & ~i) | b)
                    for y in price:
                        price[y] += prob[y]
            assert sum(price[y] for y in bits(all_bits ^ mask)) <= (
                (2 * unknown.bit_count() + 1) * (size.bit_length() - 1) * size
            )

            for extra in subsets(all_bits ^ mask):
                hazard = sum(price[y] for y in bits(extra))
                for signs in subsets(extra):
                    found = 0
                    for y in bits(unknown | extra):
                        val = influence((mask | extra) ^ y, (answer | signs) & ~y, y)
                        if y & extra:
                            assert val <= hazard
                        else:
                            assert val >= old[y] - hazard
                        qualifies = 16 * val >= 3 * size if approximate else val > 0
                        if qualifies:
                            found |= y
                    admissible = (64 * hazard <= 3 * size
                                  if approximate else not (avoid & extra))
                    if admissible:
                        assert found == unknown
                        recovered += 1
                        with_extras += bool(extra and unknown)
        return unknown_cases, recovered, with_extras

    def reduce_pins(mask, answer, approximate):
        initial, pattern = mask, answer
        while True:
            for i in bits(mask):
                val = influence(mask ^ i, answer & ~i, i)
                delete = 8 * val < 3 * size if approximate else val == 0
                if delete:
                    mask ^= i
                    answer &= ~i
                    break
            else:
                break
        loss = sum(values[(x & ~initial) | pattern] != values[(x & ~mask) | answer]
                   for x in range(size))
        deleted = initial.bit_count() - mask.bit_count()
        if approximate:
            assert 16 * loss <= 3 * size * deleted
        else:
            assert loss == 0
        return mask, answer, deleted

    return check_reduced, reduce_pins, counts, influence


def check_groups(values, influence):
    """Construct another tree, splitting on a most influential remaining bit."""
    paths = [{} for _ in values]
    positions = len(values) - 1
    occurrences = {i: 0 for i in bits(positions)}

    def visit(mask, signs):
        if mask == positions:
            return
        gain, i = max((influence(mask, signs, i), i) for i in bits(positions ^ mask))
        if not gain:
            return
        occurrences[i] += 1
        for x in range(len(values)):
            if x & mask == signs:
                paths[x][i] = occurrences[i]
        visit(mask | i, signs)
        visit(mask | i, signs | i)

    visit(0, 0)
    endpoints = omissions = 0
    for x, val in enumerate(values):
        for i in bits(positions):
            if val == values[x ^ i]:
                continue
            endpoints += 1
            group = {i}
            for j in bits(positions):
                if values[x ^ j] == values[x ^ i ^ j]:
                    group.add(j)
            assert group <= (paths[x].keys() | paths[x ^ i].keys())
            seen = {paths[x][i]}
            for j in paths[x]:
                if j == i:
                    break
                if j not in group:
                    alternate = paths[x ^ j][i]
                    assert alternate not in seen
                    seen.add(alternate)
                    omissions += 1
            assert len(seen) <= occurrences[i]
    return endpoints, omissions


def check_small():
    table_count = face_count = endpoints = omissions = 0
    totals = [[0, 0, 0, 0] for _ in range(2)]
    for n in range(5):
        for values in tables(n):
            table_count += 1
            check, reduce_pins, _, influence = faces(values)
            count, missing = check_groups(values, influence)
            endpoints += count
            omissions += missing
            for approximate in (False, True):
                seen = set()
                for mask in subsets((1 << n) - 1):
                    for answer in subsets(mask):
                        face_count += 1
                        a, b, deleted = reduce_pins(mask, answer, approximate)
                        totals[approximate][0] += deleted
                        if (a, b) not in seen:
                            seen.add((a, b))
                            for j, count in enumerate(check(a, b, approximate), 1):
                                totals[approximate][j] += count
    print("targets", table_count, "face trials", face_count)
    print("pivotal endpoints", endpoints, "omitted ancestors", omissions)
    for tag, total in zip(("exact", "approximate"), totals):
        print(tag, "deletions, outside sets, recovered masks, nonempty both", *total)


def check_positive_hazard():
    # x0 AND (x1 OR (x2 AND ... AND x8)), with x0 pinned high.
    size = 512
    values = tuple(int(bool(x & 1 and (x & 2 or (x & 508) == 508))) for x in range(size))
    _, _, counts, influence = faces(values)
    hazard = 2 * counts(1, 1)[256] + counts(1, 0)[256]
    assert 0 < 64 * hazard <= 3 * size
    for sign in (0, 256):
        assert 16 * influence(256, sign, 1) >= 3 * size
        assert 16 * influence(1, 1, 256) < 3 * size
    print("positive hazard", hazard, "of", size)


def check_binary_field():
    # Four bits, b=1, m=1. The construction requests discrepancy 1/128.
    p = 0b10000001001  # x^10 + x^3 + 1
    for d in range(2, 64):
        r = p
        while r.bit_length() >= d.bit_length():
            r ^= d << (r.bit_length() - d.bit_length())
        assert r

    def mul(x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            x <<= 1
            if x & 1024:
                x ^= p
            y >>= 1
        return z

    hist = [0] * 16
    for u in range(1024):
        # Linearity in v permits enumerating the whole image by doubling.
        rows = []
        for e in range(10):
            y, word = 1 << e, 0
            for j in range(4):
                word |= (y & 1) << j
                y = mul(u, y)
            rows.append(word)
        out = [0]
        for row in rows:
            out.extend([item ^ row for item in out])
        for word in out:
            hist[word] += 1
    total = sum(hist)
    assert total == 1024**2
    for digits in product((-1, 0, 1), repeat=4):
        used = sum(x >= 0 for x in digits)
        hits = sum(count for word, count in enumerate(hist) if all(
            bit == -1 or ((word >> j) & 1) == bit for j, bit in enumerate(digits)
        ))
        assert abs(hits - (total >> used)) * 128 <= total
    print("field words", total, "cylinder checks", 3**4)


if __name__ == "__main__":
    check_small()
    check_positive_hazard()
    check_binary_field()
