"""Oriented path and cycle representatives for the first two layers.

Each bit is one first-layer comparator in the order of traversal.
0 enters at its smaller port. A C component is closed, an H path
starts at the unmatched first-layer wire, and an S path has two free
second-layer ports. See the saturation proof in the paper.
"""
from itertools import product


def check(condition, message):
    if not condition:
        raise ValueError(message)


def strings(length):
    for bits in product("01", repeat=length):
        yield "".join(bits)


def canonical(bits, cycle):
    reverse = bits[::-1].translate(str.maketrans("01", "10"))
    if not cycle:
        return min(bits, reverse)
    return min(s[k:] + s[:k] for s in (bits, reverse) for k in range(len(s)))


def representatives(n):
    # Each entry gives (name, number of first edges, free polarity).
    # A star forbids all further free second-layer ports.
    pieces = []
    for k in range(2, n//2 + 1):
        for s in strings(k):
            if canonical(s, True) == s:
                pieces.append(("C" + s, k, None))
            if k >= 3 and s[0] != s[-1] and canonical(s, False) == s:
                pieces.append(("S" + s, k, s[0]))

    def append(remain, start, polarity, used):
        if remain == 0:
            yield tuple(sorted(used))
        for i in range(start, len(pieces)):
            code, k, free = pieces[i]
            if k > remain:
                break
            if free and polarity and free != polarity:
                continue
            yield from append(remain-k, i, free or polarity, used + [code])

    if n % 2:
        for k in range(n//2 + 1):
            for s in strings(k):
                free = str(1-int(s[-1])) if s else "*"
                yield from append(n//2-k, 0, free, ["H" + s])
    else:
        yield from append(n//2, 0, None, [])
        yield from append(n//2-1, 0, "*", ["S0"])


def encode(n, components):
    # An involution is stored as the letters of the partner array.
    first = list(range(n))
    second = first.copy()
    cursor = 0
    for name in components:
        chain = []
        if name.startswith("H"):
            chain.append(cursor)
            cursor += 1
        for digit in name[1:]:
            first[cursor], first[cursor+1] = cursor+1, cursor
            chain.extend((cursor+int(digit), cursor+1-int(digit)))
            cursor += 2
        if name.startswith("C"):
            chain = chain[-1:] + chain[:-1]
        if name.startswith("S"):
            chain = chain[1:-1]
        for i in range(1, len(chain), 2):
            a, b = chain[i-1:i+1]
            second[a], second[b] = b, a
    check(cursor == n, "opening width")
    return "".join(chr(65+i) for i in first + second)


def cases():
    for n, total in ((13, 212), (14, 136), (15, 494)):
        names = sorted(representatives(n))
        check(len(set(names)) == len(names) == total, f"names at width {n}")
        for index, components in enumerate(names):
            yield f"{n}.{index}", n, components, encode(n, components)


def specification():
    return "".join(f"{tag} {n} 6 {key}\n" for tag, n, _, key in cases())


if __name__ == "__main__":
    print(specification(), end="")
