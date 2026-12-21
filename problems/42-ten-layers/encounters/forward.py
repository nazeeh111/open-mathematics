"""Second, forward calculation for losses on the nine-wire centres."""
from itertools import combinations
from centres import bad, bits, inputs, require, step
from support import possible


def losses(rows, m, sign):
    # Work on physical coordinates. For a negative pulse an old one is
    # lost. For a positive pulse an old zero is lost.
    v = [inputs(m)]
    for row in rows:
        v.append(step(v[-1], row))
    free = [set(range(m)) - {i for pair in row for i in pair} for row in rows]
    dormant = []
    for t, wires in enumerate(free):
        dormant.append([(i, j) for i, j in combinations(sorted(wires), 2)
                        if not (v[t][i] & ~v[t][j])])
    cube = (1 << (1 << m))-1
    accepted = []
    for t in range(len(rows)):
        data = {}
        for i in sorted(free[t]):
            hit = v[t][i] if sign else cube ^ v[t][i]
            pos = [0]*m
            pos[i] = hit
            for h in range(t+1, len(rows)):
                nxt = pos.copy()
                for a, b in rows[h]:
                    # For fixed gates evaluate both possible old positions,
                    # using the actual AND and OR on the changed input bits.
                    nxt[a] = nxt[b] = 0
                    for j in (a, b):
                        x = v[h][a] ^ (pos[j] if j == a else 0)
                        y = v[h][b] ^ (pos[j] if j == b else 0)
                        nxt[a] |= (x & y) ^ v[h+1][a]
                        nxt[b] |= (x | y) ^ v[h+1][b]
                for a, b in dormant[h]:
                    x = v[h][a] ^ pos[a]
                    y = v[h][b] ^ pos[b]
                    # At most one input differs on a given path. Compute
                    # the two alternatives separately if both are possible.
                    nxt[a] |= (v[h][a] & y) ^ v[h][a]
                    nxt[b] |= (x | v[h][b]) ^ v[h][b]
                pos = nxt
            okay = 0
            for j, domain in enumerate(pos):
                end = v[-1].copy()
                end[j] ^= domain
                okay |= domain & ~bad(end)
            if okay:
                data[i] = (hit, hit & ~okay)
        accepted.append(data)
    return accepted


def reverse_mask(x, m):
    z = 0
    for w in bits(x):
        v = int(f"{w:0{m}b}"[::-1], 2)
        z |= 1 << ((1 << m)-1-v)
    return z


def check(rows, m, physical=False):
    for sign in (0, 1):
        slots = possible(rows, m, sign)
        expect = [{i: (x, y) for i, x, y in r} for r in slots]
        if sign:
            answer = losses(rows, m, 1)
        elif physical:
            answer = losses(rows, m, 0)
            expect = [{i: (reverse_mask(x, m), reverse_mask(y, m))
                       for i, (x, y) in r.items()} for r in expect]
        else:
            reflected = [tuple((m-1-j, m-1-i) for i, j in row) for row in rows]
            rev = losses(reflected, m, 1)
            answer = [{m-1-i: val for i, val in r.items()} for r in rev]
        require(answer == expect, "backward and forward deletions disagree")
