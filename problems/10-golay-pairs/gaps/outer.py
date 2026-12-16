#!/usr/bin/env python3
"""Two intervals with odd half-length. Python 3.10+, standard library.

Indices are physical unless explicitly packed into layers. In an affine row
bit zero is the constant, bit i+1 the coefficient of sign bit i.
"""
from collections import Counter
from itertools import chain
import argparse
import json

R = 3                       # radius of a layer
FRONT = 7                   # layers left for the final check
START = 2 * (FRONT + 5 - 1)


def bits(v):
    while v:
        u = v & -v
        v ^= u
        yield u.bit_length() - 1


def support(k, y):
    w = 4*y
    length = k*w+y+1
    a = b = 0
    for i in range(length):
        if k*w-y < i <= k*w:
            continue
        j, s = divmod(i, y)
        if s:
            bit = (1+s+j//2) % 2
        else:
            bit = j % 4 != 3 and j != 4*k+1
        if bit:
            a |= 1 << i
        else:
            b |= 1 << i
    assert (a | b).bit_count() == k*w+1 and not a & b
    return a, b


def edges(a, b, d):
    return (a & (a >> d)) | (b & (b >> d))


def row(a, b, d):
    u = edges(a, b, d)
    count = u.bit_count()
    assert count % 2 == 0
    return ((u ^ (u << d)) << 1) | ((count // 2) & 1)


def slot(k, w, i):
    j, s = divmod(i, w)
    return min(j, k-j), s + (w if j > k-j else 0)


def layers(k, y):
    a, b = support(k, y)
    # Two colour changes and simultaneous alternation fix these.
    assert a & 1 and a & (1 << y) and b & 2
    return pack(k, 4*y, a, b, (0, 1, y))


def pack(k, w, a, b, fixed=()):
    end = (a | b).bit_length()-1
    assert end // w == k
    n = 2*w
    rows = [[] for _ in range(k//2+1)]
    for i in fixed:
        assert 0 <= i < w
        rows[0].append(2 << (n*R + i))
    for d in range(1, end+1):
        level, _ = slot(k, w, d)
        u = row(a, b, d) ^ row(a, b, d+w)
        t = u & 1
        for i in bits(u >> 1):
            r, s = slot(k, w, i)
            assert abs(r-level) <= R
            t ^= 2 << ((r-level+R)*n + s)
        rows[level].append(t)
    return tuple(tuple(sorted(group)) for group in rows)


def insert(rows, piv):
    """Return False on the equation 1 = 0. Pivot at the highest site."""
    for u in rows:
        while u > 1:
            s = u.bit_length()-2
            v = piv.get(s)
            if v is None:
                piv[s] = u
                break
            u ^= v
        if u == 1:
            return False
    return True


def shift(u, distance):
    if distance >= 0:
        return ((u & ~1) << distance) | (u & 1)
    assert not (u & ~1) & ((1 << -distance)-1)
    return ((u & ~1) >> -distance) | (u & 1)


def step(n, layer, state):
    """Project away the highest level, then rebase for the next layer."""
    piv = {}
    if state is None or not insert(chain(layer, state), piv):
        return None
    return tuple(shift(v, n) for i, v in sorted(piv.items()) if i < 2*R*n)


def forms(piv, slots):
    # Back substitution in increasing site order, introducing a fresh bit
    # for each free sign. Do not introduce variables for unoccupied sites.
    u = {}
    f = 0
    for i in sorted(slots):
        if i not in piv:
            f += 1
            u[i] = 1 << f
        else:
            r = piv[i] ^ (2 << i)
            t = r & 1
            for j in bits(r >> 1):
                t ^= u[j]
            u[i] = t
    assert f + len(piv) == len(slots)
    return {slots[i]: t for i, t in u.items()}


def exact(a, b, signs, last):
    """Return first fatal offset after solving simultaneous integer lags.

    Each edge contributes one Walsh character of the free bits, with a
    constant sign. Keep evaluations of an independent set of linear forms.
    Only a new independent form doubles the current set of possibilities.
    """
    end = (a | b).bit_length()-1
    piv, alive = {}, [0]
    for offset in range(min(last+1, end)):
        d = end-offset
        terms = Counter()
        for i in bits(edges(a, b, d)):
            v = signs[i] ^ signs[i+d]
            terms[v >> 1] += 1-2*(v & 1)
        values = []
        for v, count in terms.items():
            if not count:
                continue
            tag = 0
            while v:
                i = v.bit_length()
                if i in piv:
                    u, label = piv[i]
                    v ^= u
                    tag ^= label
                else:
                    label = 1 << len(piv)
                    piv[i] = (v, label)
                    tag ^= label
                    alive.extend([x | label for x in alive])
                    if len(alive) > 2**22:
                        raise RuntimeError("resource guard, no conclusion")
                    break
            values.append((tag, count))
        if not values:
            continue
        assert sum(c for _, c in values) % 4 == 0
        alive = [x for x in alive if not sum(
            -c if (x & v).bit_count() % 2 else c for v, c in values)]
        if not alive:
            return offset
    raise RuntimeError("these lags do not suffice")


class Front:
    """Use a representative length for exactly the retained sites."""
    def __init__(self, k, w, a, b, fixed, last):
        self.last = last
        n = 2*w
        self.a, self.b = a, b
        self.slots = {}
        fc = len(fixed)
        for i in bits(self.a | self.b):
            r, s = slot(k, w, i)
            if r < fc+R:
                self.slots[r*n+s] = i
        self.piv = {}
        self.distance = (fc-1-R)*n
        self.possible = insert((shift(v, (j-R)*n)
                                for j, group in enumerate(fixed)
                                for v in group), self.piv)

    def check(self, state):
        if not self.possible or state is None:
            return None
        piv = self.piv.copy()
        if not insert((shift(v, self.distance) for v in state), piv):
            return None
        signs = forms(piv, self.slots)
        return exact(self.a, self.b, signs, self.last)


def certify(y, trace=False):
    assert y >= 3 and y % 2
    result = {"gap": y}
    ends = []
    total = 0
    for k in range(1, START):
        stop = Front(k, 4*y, *support(k, y), layers(k, y), 8*y-1).check(())
        if stop is not None:
            ends.append(stop)
            total += 1
            if trace:
                print("finite", k, stop)
    result["short_pass"] = total
    for parity in (0, 1):
        k0 = START+parity
        template = layers(k0, y)
        bulk = template[5]
        assert set(template[5:-5]) == {bulk}
        assert layers(k0+2, y) == template[:-5]+(bulk,)+template[-5:]
        outer = Front(k0, 4*y, *support(k0, y), template[:FRONT], 8*y-1)
        state = ()
        for layer in reversed(template[FRONT:]):
            state = step(8*y, layer, state)
        seen, count, k = {}, 0, k0
        while state not in seen:
            seen[state] = k
            stop = outer.check(state)
            if stop is not None:
                count += 1
                ends.append(stop)
                if trace:
                    print("projected", k, stop)
            state = step(8*y, bulk, state)
            k += 2
        result["odd" if parity else "even"] = [seen[state], k-seen[state], count]
    result["last"] = max(ends, default=-1)
    return result


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run with assertions enabled")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("gaps", type=int, nargs="*")
    cli.add_argument("--trace", action="store_true")
    args = cli.parse_args()
    for y in args.gaps or range(3, 26, 2):
        print(json.dumps(certify(y, args.trace), sort_keys=True), flush=True)
