"""Verify a first-exchange refutation using only scalar simulation.

The headerless stream gives one test per node in preorder.
Each number is a little-endian unsigned 16-bit word at the specified cut.
This checker does not compute the auxiliary square ordering.
"""
from pathlib import Path
import lzma
import struct


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def verify(n, d, data, initial, allow_word, allow_gate):
    """Refute every allowed completion, with d layers and n wires."""
    require(2 <= n <= 16 and d >= 1, "bad dimensions")
    require(len(data) % 2 == 0, "incomplete word")
    full = (1 << n)-1
    require(len(initial) == d, "wrong depth")
    count = leaves = 0
    words = struct.iter_unpack("<H", data)
    forced = [[] for _ in range(d)]
    free = [full]*d
    for t, row in enumerate(initial):
        for a, b in row:
            require(0 <= a < b < n, "gate out of range")
            i, j = 1 << a, 1 << b
            require(free[t] & (i | j) == (i | j), "initial overlap")
            free[t] ^= i | j
            forced[t].append((i, j))
    blocked = set()

    def visit():
        nonlocal count, leaves
        code = next(words, None)
        require(code is not None, "missing branch")
        x = code[0]
        count += 1
        require(x <= full and allow_word(x), "inadmissible test")
        # The first exchange not prescribed by forced must appear on this run.
        options = []
        for t, row in enumerate(forced):
            ones = free[t] & x
            zeroes = free[t] & ~x
            while ones:
                i = ones & -ones
                partners = zeroes & -(i << 1)
                while partners:
                    j = partners & -partners
                    e = (t, i, j)
                    if e not in blocked and allow_gate(i, j):
                        options.append(e)
                    partners -= j
                ones -= i
            for i, j in row:
                if x & i and not x & j:
                    x ^= i | j
        sorted_already = not (x & ~(x >> 1) & (full >> 1))
        if not options:
            require(not sorted_already, "unjustified leaf")
            leaves += 1
            return
        for e in options:
            t, i, j = e
            require(free[t] & (i | j) == i | j and e not in blocked, "illegal gate")
            free[t] ^= i | j
            forced[t].append((i, j))
            visit()
            forced[t].pop()
            free[t] ^= i | j
            blocked.add(e)
        if sorted_already:
            visit()
        for e in options:
            blocked.remove(e)

    visit()
    require(next(words, None) is None, "trailing data")
    return count, leaves


def check(n, d, data):
    """Refute depth d with the first layer fixed to disjoint consecutive pairs."""
    first = sum(1 << i for i in range(0, n-1, 2))
    return verify(n, d-1, data, [()]*(d-1), lambda x: x & ~(x >> 1) & first == 0,
                  lambda i, j: True)


def verify_side(m, rows, side, edges, data):
    """One exterior block with all its incidences specified, centre held fixed."""
    a = len(edges)
    n = m+a
    require(side in (0, 1) and a, "bad exterior block")
    require(all(0 < e < 1 << m and e.bit_count() == 2 for e in edges), "bad incidences")
    start = 0 if side else a
    fixed = [tuple((u+start, v+start) for u, v in r) for r in rows]
    centre = ((1 << m)-1) << start

    def allowed(x):
        for i, pair in enumerate(edges):
            if side == 0:
                if (x >> i) & 1 and (x >> a) & pair != pair:
                    return False
            elif not (x >> (i+m)) & 1 and x & pair:
                return False
        return True

    return verify(n, len(rows), data, fixed, allowed,
                  lambda i, j: not (i & centre and j & centre))


def audit(root):
    for n, d in ((3, 2), (4, 2), (5, 4), (6, 4), (7, 5), (8, 5), (9, 6)):
        data = lzma.decompress((root/f"s{n}.bin.xz").read_bytes())
        count, leaves = check(n, d, data)
        print(n, d, count, leaves, "closed", flush=True)
        if n == 5:
            for corrupt in (b"", b"\0\0", b"\1\0", data[:-2], data+b"\0\0", data[:-1]):
                try:
                    check(n, d, corrupt)
                except ValueError:
                    continue
                raise ValueError("damaged proof accepted")


if __name__ == "__main__":
    audit(Path(__file__).resolve().parent/"proofs")
