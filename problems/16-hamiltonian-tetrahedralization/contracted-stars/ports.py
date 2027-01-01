"""Routings for the 211-site polytope. Only abstract contacts are used here."""

from collections import Counter
from itertools import combinations

from family import cyclic, edges

APEX = 20
BLACK = frozenset([1, 4, 7, 8, 10, 14, 16, 18])
PENTAGONS = range(2, 12)
CHANGED = {2, 3, 5}
RIM = [0, 1, 2, 3, 4]
SQUARE = [0, 1, 10, 5]
EAR = [1, 6, 10]
RAW = ("1234", "0234", "0134", "0124", "0123")
SINGLES = tuple(str(i) + str(j) for i, j in combinations(range(5), 2))
TWO = ("0423", "0413", "0412", "0312", "1423")
CROSS = ("0213", "0214", "0314", "0324", "1324")
ALL = RAW + SINGLES + TWO + CROSS
TRI = ("01", "02", "12")


def template(diagonal):
    """Faces are indexed as in the contact calculation, with 0 the opening."""
    assert diagonal in (0, 1)
    f = [RIM]
    for i in range(5):
        j = (i + 1) % 5
        f.append([i, j, 5 + j, 10 + i, 5 + i])
    for i in range(5):
        j = (i + 1) % 5
        f.append([10 + i, 5 + j, 10 + j, 15 + j, 15 + i])
    f.append([15, 16, 17, 18, 19])
    assert all(len(set(r) & BLACK) == 2 for r in f)
    assert all(not ({a, b} <= BLACK) for a, b in edges(f))
    assert len(BLACK - set(f[0]) - set(f[1])) == 5
    for i in PENTAGONS:
        t = f[i]
        (j,) = [j for j in range(5) if {t[(j + 1) % 5], t[(j + 4) % 5]} <= BLACK]
        f[i] = t[j:] + t[:j]
    f.append(EAR)
    if diagonal:
        f[1] = [0, 1, 5]
        f.append([1, 10, 5])
    else:
        f[1] = [0, 1, 10]
        f.append([0, 10, 5])
    return f


def dual(diagonal):
    f = template(diagonal)
    inc = edges(f)
    assert all(len(v) == 2 for v in inc.values())
    return [
        [sum(inc[tuple(sorted(e))]) - i for e in cyclic(t)] for i, t in enumerate(f)
    ]


def pairs(labels, word):
    for j in range(0, len(word), 2):
        yield labels[int(word[j])], labels[int(word[j + 1])]


def circuit(near, row):
    """Trace from the opening, requiring all passages and no closed component."""
    x, v = 0, near[0][int(row[0][0])]
    length = sum(map(len, row)) // 2
    n = 1
    while v:
        i = row[v].index(str(near[v].index(x)))
        x, v = v, near[v][int(row[v][i ^ 1])]
        n += 1
        assert n <= length
    return n == length


def profiles(diagonal, changed, options=ALL):
    near = dual(diagonal)
    back = [[1 << near[j].index(k) for j in ns] for k, ns in enumerate(near)]
    use = [0] * len(near)
    forbid = [0] * len(near)
    row = [None] * len(near)
    answers = {}

    def choices(i):
        if i == 0:
            return SINGLES
        if i not in PENTAGONS:
            return TRI
        return options if i in changed else RAW

    menus = [
        [(s, sum(1 << int(j) for j in s)) for s in choices(i)] for i in range(len(near))
    ]

    def search(wait):
        if not wait:
            if circuit(near, row):
                answers.setdefault(row[0], tuple(row))
            return
        short = None
        for i in wait:
            pool = [
                (s, m)
                for s, m in menus[i]
                if (m & use[i]) == use[i] and not (m & forbid[i])
            ]
            if not pool:
                return
            if short is None or len(pool) < len(short):
                short, chose = pool, i
        others = [i for i in wait if i != chose]
        for s, m in short:
            row[chose] = s
            for k, v in enumerate(near[chose]):
                (use if m >> k & 1 else forbid)[v] ^= back[chose][k]
            search(others)
            for k, v in enumerate(near[chose]):
                (use if m >> k & 1 else forbid)[v] ^= back[chose][k]

    search(list(range(len(near))))
    return answers


def check():
    assert len(set(ALL)) == 25
    assert all(len(set(w)) == len(w) for w in ALL)
    for s in ALL:
        assert all(a < b for a, b in pairs("01234", s))
        if len(s) == 4:
            assert s[0] < s[2]
            assert (s in CROSS) == (s[2] < s[1] < s[3])
    for d in (0, 1):
        stats = Counter()
        for changed in combinations(PENTAGONS, 2):
            possible = profiles(d, changed)
            stats[len(possible)] += 1
            assert len(possible) < 10
        print("Diagonal", d, "two changed disks", sorted(stats.items()))
        assert not profiles(d, ())
    answer = profiles(1, CHANGED, SINGLES + TWO)
    assert set(answer) == set(SINGLES)
    for s in sorted(answer):
        print(*answer[s])
    return answer


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep Python assertions enabled.")
    check()
