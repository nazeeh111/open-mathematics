"""Integer checks for the bridge inequalities, with an example of failed reach."""
from itertools import permutations, product
from math import factorial


def payment(j):
    """The charge, the number of exceptional outputs, and the cap on b."""
    for high, cash, count, b in ((148, 8725, 4, 30), (215, 6544, 3, 30),
                                 (226, 4259, 3, 20), (230, 3155, 3, 15),
                                 (236, 1654, 3, 8)):
        if j <= high:
            return cash, count, b
    raise ValueError(j)


def bridge_arithmetic():
    first, second, cap = 268, 248, 236
    big = first**2
    total = 3 * big - 2 * 10**4
    target = total - first * (first-second)
    assert (big, total, target) == (71824, 195472, 190112)
    for d, c in enumerate((1, 4, 21, 96, 442, 2027, 9296, 42628, 195472)):
        assert c**8 <= total**d < (c+1)**8

    proper = (1, 1, 2, 3, 10, 20, 48, 96)
    assert all(u**8 <= first**s for s, u in enumerate(proper))
    assert max(proper[t]*proper[8-t] for t in range(1,8)) == 100
    assert 25*63824 >= 22*big
    cases = []
    for kind, limit in enumerate((first, second, cap)):
        for j in range(limit+1):
            a = first if kind == 0 else second
            pay = 0
            if kind == 2:
                pay, r, b = payment(j)
                assert r * ((12*81+5*b)**2 - (12*81)**2) <= 144 * pay
            d = a*a - j*j
            twice = 2 * big - d - 2 * pay
            assert 2 * big >= twice >= max(2*j*j, 63824+j*j)
            assert 17 * twice >= 24 * j * (j+100)
            assert 289 * twice >= 288 * (j+100)**2
            cases.append((j, kind, d, pay))
    n = 0
    minimum = None
    for (j, g, d, p), (k, h, e, q) in product(cases, repeat=2):
        z = 4 * (big-j*k) - d - e - (0 if g == h == 0 else 4*(total-target))
        assert 0 <= z <= 4*target
        slack = 14 * z * (8 * target - z) - 200 * big * (d+e+2*(p+q))
        assert slack >= 0
        if p+q > 0 and (minimum is None or slack < minimum):
            minimum = slack
        n += 1
    print("types", len(cases), "ordered pairs", n, "minimum paid slack", minimum)


def binary(n):
    if n == 1:
        return []
    m = n // 2
    small = binary(m)
    both = small + [tuple(x+m for x in e) for e in small]
    return both + [(x,x+m) for x in range(m)] + both


def join(a, b, c, d, m):
    def shift(word):
        return [tuple(i+m for i in e) for e in word]
    return a + shift(b) + [(i,i+m) for i in range(m)] + c + shift(d)


def profile(n, events):
    """Build rankings, reject repeated pairs and compute event predecessors."""
    p = list(range(n))
    men = [[i] for i in range(n)]
    women = [[i] for i in range(n)]
    start, end = [-1]*n, [-1]*n
    past = []
    for r, e in enumerate(events):
        assert 2 <= len(e) == len(set(e))
        old = p.copy()
        closure = 1 << r
        for i, x in enumerate(e):
            y = old[e[(i+1) % len(e)]]
            assert y not in men[x] and x not in women[y]
            men[x].append(y)
            women[y].insert(0, x)
            p[x] = y
            if end[x] < 0:
                start[x] = r
            else:
                closure |= past[end[x]]
            end[x] = r
        past.append(closure)
    assert min(start) >= 0
    for row in men+women:
        row.extend(i for i in range(n) if i not in row)
        assert sorted(row) == list(range(n))
    holes = n*(n-1)-sum(map(len, events))
    return men, women, start, end, past, holes


def ideals(past):
    masks = [0]
    for i, p in enumerate(past):
        need = p ^ (1 << i)
        masks += [s | (1 << i) for s in masks if not need & ~s]
    return masks


def example():
    s = "54 35 13 21 02 65 64 63 62 61 60 05 03 13 14 24 73 75 74 70 71 72 34 45 50 02 21"
    ex = [tuple(map(int,x)) for x in s.split()]
    men, women, first, last, past, holes = profile(8, ex)
    misses = [(j,i) for j in range(8) for i in range(8) if not (past[last[i]] >> first[j]) & 1]
    assert misses == [(7,6)] and holes == 2
    masks = ideals(past)
    a = [s for s in masks if s >> last[6] & 1]
    b = [s for s in a if not s >> first[7] & 1]
    assert (len(masks),len(a),len(b)) == (48,29,6)
    print("men", *("".join(map(str,u)) for u in men))
    print("women", *("".join(map(str,u)) for u in women))

    def stable(p):
        for i, w in enumerate(p):
            for v in men[i]:
                if v == w:
                    break
                if women[v].index(i) < women[v].index(p.index(v)):
                    return False
        return True

    def assignment(s):
        p = list(range(8))
        for r, (x,y) in enumerate(ex):
            if s >> r & 1:
                p[x], p[y] = p[y], p[x]
        return tuple(p)

    verified = {p for p in permutations(range(8)) if stable(p)}
    assert len(verified) == 48 and verified == {assignment(s) for s in masks}
    assert len({(i,w) for p in verified for i,w in enumerate(p)}) == 62
    print("assignments", factorial(8), "stable", len(verified), "stable pairs", 62,
          "reach failures", misses, "a", len(a), "b", len(b))
    h = binary(8)
    part = join(h, h, ex, ex, 8)
    _, _, fi, la, pred, skipped = profile(16,part)
    assert skipped == 4 and all(c >> t & 1 for t in fi for c in [pred[k] for k in la])
    cuts = ideals(pred)
    two = sum(1 for s in cuts if s >> la[6] & 1 and s >> la[14] & 1)
    assert two == len(a)**2 + len(b)**2
    print("size 16", len(cuts), "two outputs", two, "all swaps", len(a)**2,
          "one omission", len(b)**2)
    larger = join(part, binary(16), binary(16), binary(16), 16)
    assert profile(32,larger)[-1] == 4
    print("size 32 verified changes", sum(map(len,larger)))


def crossing():
    # Each event transfers the woman at the next position to the current one.
    # The two middle cycles respectively use one and seven of the first eight.
    w = [
        (7, 4, 5, 6, 1, 2, 3),
        (0, 1, 5, 2, 4, 3, 6),
        (8, 13, 10, 14, 12, 9, 11),
        (15, 10, 11, 12, 9, 13, 14),
        (7, 12, 10, 11, 14, 9, 13, 15),
        (8, 5, 6, 0, 3, 2, 4, 1),
        (0, 1, 2, 4, 6, 3, 5),
        (7, 6, 1, 3, 2, 5, 4),
        (15, 9, 12, 13, 11, 14, 10),
        (8, 10, 13, 14, 9, 12, 11),
    ]
    _, _, first, last, past, holes = profile(16, w)
    assert [len(set(e) & set(range(8))) for e in w[4:6]] == [1,7]
    misses = [(j,i) for j in range(16) for i in range(16) if not (past[last[i]] >> first[j]) & 1]
    assert misses == [(0,15),(15,0)] and holes == 168
    cuts = ideals(past)
    assert len(cuts) == 26
    for x, y in misses:
        selected = [s for s in cuts if s >> last[y] & 1]
        assert len(selected) == 8
        assert sum(not s >> first[x] & 1 for s in selected) == 1
    print("unequal halves", 256-holes, "pairs", len(cuts), "ideals", "failures", misses)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    bridge_arithmetic()
    example()
    crossing()
