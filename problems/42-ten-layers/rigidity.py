"""Finite controls for the cube rigidity proof. The proof is noncomputational."""
from itertools import permutations, product

from cubes import perfect
from projections import apply, masks, require


def edges(d):
    return [(x, x | 1 << i) for x in range(1 << d) for i in range(d)
            if not (x >> i & 1)]


def recursive(schedule, vertices):
    """Check for the common last direction and recurse on both faces."""
    if not schedule:
        return len(vertices) == 1
    delta = {x ^ y for x, y in schedule[-1] if x in vertices}
    if len(delta) != 1:
        return False
    bit = next(iter(delta))
    return all(recursive(schedule[:-1], {x for x in vertices if bool(x & bit) == value})
               for value in (False, True))


def schedules(d):
    """All decompositions of the cube edges into d ordered perfect matchings."""
    n = 1 << d
    full = (1 << n)-1
    available = [n-1]*n
    layers = [[] for _ in range(d)]

    def visit(t, mask):
        if t == d:
            yield layers
            return
        if not mask:
            yield from visit(t+1, full)
            return
        x = (mask & -mask).bit_length()-1
        options = available[x]
        while options:
            delta = options & -options
            options -= delta
            y = x ^ delta
            if not mask >> y & 1:
                continue
            available[x] ^= delta
            available[y] ^= delta
            layers[t].append((x, y))
            yield from visit(t, mask ^ (1 << x) ^ (1 << y))
            layers[t].pop()
            available[x] ^= delta
            available[y] ^= delta

    yield from visit(0, full)


def aligned(net, output, d):
    """Reconstruct input coordinates from the minimum tree and one switch."""
    n = 1 << d
    mate = []
    for row in net:
        f = list(range(n))
        for a, b in row:
            f[a], f[b] = b, a
        mate.append(f)
    source = []
    for i in range(n):
        tag = 0
        seen = set()
        for t in range(d):
            a, b = sorted((i, mate[t][i]))
            require(a != b, "missing gate")
            pos = b
            for r in range(t+1, d):
                pos = min(pos, mate[r][pos])
            axis = output[pos]
            require(axis.bit_count() == 1 and axis not in seen, "non-atom or repeated atom")
            if i == b:
                tag |= axis
            seen.add(axis)
            i = a
        require(output[i] == 0, "not the root")
        source.append(tag)
    require(sorted(source) == list(range(n)), "invalid input labels")
    transported = []
    for layer in net:
        new = []
        for a, b in layer:
            u, v = source[a], source[b]
            require((u ^ v).bit_count() == 1, "gate is not a cover")
            source[a], source[b] = u & v, u | v
            new.append((source[a], source[b]))
        transported.append(new)
    require(source == list(output), "wrong label propagation")
    require(sorted(sum(transported, [])) == sorted(edges(d)), "missing cover")
    require(recursive(transported, set(range(n))), "not recursive")


def arbitrary():
    """Width 8 with a fixed first layer, all perfect layers 2 and 3.

    Derive every possible cube labeling directly from the 256-bit columns.
    The number of strict predecessors or successors must meet its cube bound.
    """
    n, d = 8, 3
    first = tuple((i, i+1) for i in range(0, 8, 2))
    rows = list(perfect(tuple(range(8))))
    target = edges(d)
    count = tested = 0
    for second, last in product(rows, repeat=2):
        net = first, second, last
        tested += 1
        y = apply(net, masks(n))
        # Sorted words force the bottom and top labels to positions 1 and 8.
        if y[0].bit_count() != 1 or y[7].bit_count() != 255:
            continue
        relation = [[not y[i] & ~y[j] for j in range(n)] for i in range(n)]
        one = [i for i in range(1, n-1) if sum(relation[i]) >= 4]
        two = [i for i in range(1, n-1) if sum(z[i] for z in relation) >= 4]
        for low, high in product(permutations(one, 3), permutations(two, 3)):
            if set(low) & set(high):
                continue
            pos = [0, low[0], low[1], high[0], low[2], high[1], high[2], 7]
            if all(relation[pos[i]][pos[j]] for i, j in target):
                aligned(net, [pos.index(k) for k in range(n)], d)
                count += 1
    require(tested == 105**2, "missing test circuit")
    print(f"Reconstructed {count} output labelings among {tested} arbitrary continuations.")


def audit():
    arbitrary()
    expected = [(1, 1), (2, 2), (24, 12), (44160, 576)]
    for d, pair in enumerate(expected, 1):
        n, candidates, valid = 1 << d, 0, 0
        test = edges(d)
        for net in schedules(d):
            candidates += 1
            y = apply(net, masks(n))
            ok = all(not y[i] & ~y[j] for i, j in test)
            require(ok == recursive(net, set(range(n))), "incorrect recursive criterion")
            valid += int(ok)
        require((candidates, valid) == pair, "wrong number of schedules")
        print(f"Cube of dimension {d}: {valid} of {candidates} schedules order all inputs.",
              flush=True)


if __name__ == "__main__":
    audit()
