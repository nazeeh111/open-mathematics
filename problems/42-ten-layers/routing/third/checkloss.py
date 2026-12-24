"""Check witnesses to impossible losses by forward binary simulation."""
from functools import lru_cache
from itertools import combinations

from centres import bits, inputs, require, step
from profiles import ALL, COLUMNS


def exchange(words, i, j):
    # Each set bit denotes one word. Move words with (1,0) to (0,1).
    affected = words & COLUMNS[i] & ~COLUMNS[j]
    delta = (1 << j)-(1 << i)
    return (words ^ affected) | (affected << delta if delta > 0 else affected >> -delta)


@lru_cache(8192)
def optional(idle, pairs):
    # Enumerate all matchings of the available gates that are inactive
    # on the centre. A still free wire may lose the token it carries.
    if not idle:
        return (((), ()),)
    i = (idle & -idle).bit_length()-1
    rest = idle ^ (1 << i)
    out = [(edges, (i,)+free) for edges, free in optional(rest, pairs)]
    for a, j in pairs:
        if a == i and rest >> j & 1:
            for edges, free in optional(rest ^ (1 << j), pairs):
                out.append((((a, j),)+edges, free))
    return tuple(out)


def prepare(rows):
    data = []
    v = inputs(9)
    for row in rows:
        idle = ALL ^ sum((1 << a)+(1 << b) for a, b in row)
        legal = [(i, j) for i, j in combinations(bits(idle), 2) if not v[i] & ~v[j]]
        data.append((tuple(row), idle, legal))
        v = step(v, row)
    return data


def transfer(words, mandatory, possible, sign, other):
    for a, b in mandatory:
        words = exchange(words, a, b) if sign else exchange(words, b, a)
    answer = 0
    for extra, free in possible:
        z = words
        for a, b in extra:
            z = exchange(z, a, b) if sign else exchange(z, b, a)
        for i in free:
            if not (other >> i & 1):
                z |= (z & COLUMNS[i]) >> (1 << i)
        answer |= z
    return answer


def gates(data, selected, sign):
    for t, (row, idle, legal) in enumerate(data):
        used = [0, 0]
        for key in selected:
            if key[t+1] != "-":
                used[int(key[0])] |= 1 << int(key[t+1])
        require(not used[0] & used[1] and not (used[0] | used[1]) & ~idle, "slot collision")
        reserved = used[0] | used[1]
        pairs = tuple((i, j) for i, j in legal if not ((1 << i | 1 << j) & reserved))
        yield row, optional(idle, pairs), sign, used[1-sign]


def blocked(data, group, reasons):
    blocks = {}
    for v in reasons:
        count, z = divmod(v, 1024)
        side, x = divmod(z, 512)
        require(1 <= count <= x.bit_count(), "bad loss request")
        require((side, x) not in blocks, "repeated word")
        blocks[side, x] = count
    for side in (0, 1):
        if not any(s == side for s, x in blocks):
            continue
        transitions = list(gates(data, group, side))
        for (s, x), count in blocks.items():
            if s != side:
                continue
            reachable = 1 << x
            for tr in transitions:
                reachable = transfer(reachable, *tr)
            k = x.bit_count()-count
            final = 512-(1 << (9-k)) if s else (1 << k)-1
            require(not (reachable >> final & 1), "claimed loss is feasible")
    return blocks


def impossible(options, group, blocks):
    # The thresholds are <= 9, so separate 5-bit fields fit every sum.
    over = sum(16 << (5*i) for i in range(len(blocks)))
    initial = sum((16-k) << (5*i) for i, k in enumerate(blocks.values()))
    choices = {}
    for key in set(group):
        sign = int(key[0])
        labels = []
        for origins, once, twice in sorted(options[key]):
            pay = sum(1 << (5*i) for i, (s, x) in enumerate(blocks)
                      if s == sign and not (origins | once) & x)
            if (initial+pay) & over:
                continue
            labels.append((origins, once, twice, pay))
        if not labels:
            return True
        choices[key] = labels
    keys = sorted(group, key=lambda k: (len(choices[k]), k))
    lengths = [0]*(len(keys)+1)
    cover = [0]*(len(keys)+1)
    for j in reversed(range(len(keys))):
        lengths[j] = lengths[j+1]+max(e[0].bit_count() for e in choices[keys[j]])
        cover[j] = cover[j+1]
        for e in choices[keys[j]]:
            cover[j] |= e[0]

    @lru_cache(65536)
    def visit(j, need, paid1, paid2, used, start):
        if j == len(group):
            return bool(need)
        if need & ~cover[j] or not len(group)-j <= need.bit_count() <= lengths[j]:
            return True
        labels = choices[keys[j]]
        repeat = j+1 < len(keys) and keys[j] == keys[j+1]
        for i in range(start, len(labels)):
            mask, a, b, price = labels[i]
            if mask & ~need or a & paid2 or b & paid1 or (used+price) & over:
                continue
            if not visit(j+1, need ^ mask, paid1 | a, paid2 | b | (paid1 & a),
                         used+price, i if repeat else 0):
                return False
        return True

    result = visit(0, ALL, 0, 0, initial, 0)
    visit.cache_clear()
    return result
