"""Compute the abelianization of the marked normal closure in the class-seven quotient."""

from collections import deque
from contextlib import redirect_stdout
from io import StringIO

with redirect_stdout(StringIO()):
    import alternating_bound as base
    from prefix_bound import refined

ideals = dict(base.relations)
ideals[7] = refined
offsets = [0]
for d in range(1, 8):
    offsets.append(offsets[-1] + len(base.words[d]))


def reduce_degree(v, d):
    out = 0
    while v:
        i = v.bit_length() - 1
        if i in ideals[d]:
            v ^= ideals[d][i]
        else:
            bit = 1 << i
            out |= bit
            v ^= bit
    return out


def pack(parts):
    return sum(v << offsets[i] for i, v in enumerate(parts))


def unpack(v):
    return tuple(
        (v >> offsets[i]) & ((1 << len(base.words[i + 1])) - 1) for i in range(7)
    )


def difference(parts, letter):
    """Positive part of conjugation minus its input, modulo the given truncation."""
    degrees = len(parts)
    out = [0] * degrees
    for i, v in enumerate(parts[:-1], 1):
        if not v:
            continue
        left = base.multiply(letter, 1, v, i)
        out[i] ^= left ^ base.multiply(v, i, letter, 1)
        if i + 1 < degrees:
            out[i + 1] ^= base.multiply(left, i + 1, letter, 1)
    return tuple(reduce_degree(v, i) for i, v in enumerate(out, 1))


def orbit():
    # Conjugates of the first marking by the subgroup on the other three.
    start = (1, 0, 0, 0, 0)
    seen = {start}
    todo = deque([start])
    while todo:
        x = todo.popleft()
        for letter in (2, 4, 8):
            dx = difference(x, letter)
            y = tuple(v ^ w for v, w in zip(x, dx))
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen


def pair_square(y):
    # [a,a^h] = (a a^h)^2. The positive part of the product starts in degree 2.
    r = list(y)
    r[0] ^= 1
    for i in range(1, 5):
        r[i] ^= base.multiply(1, 1, y[i - 1], i)
    assert r[0] == 0
    square = [0] * 7
    for i in range(2, 6):
        for j in range(2, min(5, 7 - i) + 1):
            square[i + j - 1] ^= base.multiply(r[i - 1], i, r[j - 1], j)
    return pack([reduce_degree(v, i) for i, v in enumerate(square, 1)])


def main():
    basis = {}
    queue = deque()

    def insert(row):
        while row:
            k = row.bit_length() - 1
            if k not in basis:
                basis[k] = row
                queue.append(row)
                return
            row ^= basis[k]

    conjugates = orbit()
    for u in sorted(conjugates):
        insert(pair_square(u))
    initial = len(basis)
    while queue:
        parts = unpack(queue.popleft())
        for letter in (1, 2, 4, 8):
            insert(pack(difference(parts, letter)))
    print("Degree-five conjugate prefixes:", len(conjugates))
    print("Initial rank of the pair commutators:", initial)
    print("Binary dimension of the derived subgroup:", len(basis))
    print("Binary dimension of the normal closure abelianization:", 153 - len(basis))


if __name__ == "__main__":
    main()
