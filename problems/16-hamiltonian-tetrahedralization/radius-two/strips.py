"""Small exact checks for the red-apex and strip alternatives in the paper."""
from itertools import product
from profiles import SIDE, ONE, FULL, EMPTY, L, combine, end_bands


def ordinary():
    states = [L]
    for i, x in enumerate(states):
        for y in states[:i+1]:
            for a, b in ((x, y), (y, x)):
                for side in SIDE:
                    if a == b == L and side == EMPTY:
                        continue
                    new = combine(a, side, b)
                    if new not in states:
                        states.append(new)
    assert len(states) == 22
    for item in states:
        assert '0123' in item.profile
        if item.width:
            assert {'13', '03'} & item.profile
        for s, t in product(SIDE, repeat=2):
            if item == L and s == t == EMPTY:
                continue
            assert any(len(w) == 2 for w in end_bands(s, item, t))
    for s in (ONE, FULL):
        assert '0123' in s and {'13', '03'} & s
    print("All 22 ordinary profiles and all nonempty end bands passed")


def paths(m, k):
    """Red-green incidence along a strip advances by one on at least one side."""
    def extend(i, j):
        if (i, j) == (k, m-1):
            yield ((i, j),)
        else:
            for r,s in ((1,0),(1,1),(0,1)):
                if i+r > k or j+s >= m:
                    continue
                for tail in extend(i+r, j+s):
                    yield ((i, j),) + tail
    yield from extend(0,0)


def strips():
    words = decorations = 0
    for m in range(1, 6):
        for k in range(2, 11):
            for path in paths(m, k):
                green = [{j for a,j in path if a == i} for i in range(k+1)]
                red = [{i for i,b in path if b == j} for j in range(m)]
                if any(len(neighbors) + (j > 0) + (j + 1 < m) < 4
                       for j,neighbors in enumerate(red)):
                    continue
                words += 1
                assert k >= m+2
                assert all(1 <= len(a) <= 2 for a in green)
                assert green[1] == {0} and green[k-1] == {m-1}
                choices = [0, k] + [i for i in range(1,k) if len(green[i]) == 2]
                for bit in product((0,1), repeat=len(choices)):
                    virtual = {j for j,b in zip(choices,bit) if b}
                    if any(neighbors <= virtual for neighbors in red):
                        continue
                    decorations += 1
                    if k == 3:
                        assert m == 1 and red == [set(range(4))]
                        assert not {1,2} & virtual
                        continue
                    assert k >= 4
                    hidden = virtual - {0,k}
                    i = min(hidden) if hidden else 2
                    assert 2 <= i <= k-2
                    assert not {i-1,i+1} & virtual
                    if i in virtual:
                        assert len(green[i]) == 2
                    lo, hi = max(green[i-1]), min(green[i+1])
                    lower = set(range(lo,hi+1))
                    assert green[i] <= lower
                    assert 1 <= len(lower) <= 2
                    assert all(neighbors - {i} for neighbors in red)
    print("Incidence lists",words,"decorated lists",decorations)

if __name__ == '__main__':
    ordinary()
    strips()
