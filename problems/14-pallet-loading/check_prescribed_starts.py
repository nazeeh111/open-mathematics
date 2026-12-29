"""Finite arithmetic checks of the obstruction in prescribed-starts.md.

Self-contained. The impossibility proof is the fixed-partition argument
in the note. This program checks its times, pair switches, width, price,
counts and positive replacement packings.
"""

from itertools import combinations

if not __debug__:
    raise RuntimeError('enable assertions')

BALANCED = ("BBBABAABAA", "AABBABBAAB", "AAAABABBBB")
SMALL = ("BBBABAAAA", "AABBABAAB", "AAAABABBB")


def timeline(word, a, b):
    y = 0
    out = []
    for letter in word:
        z = y + (b if letter == 'B' else a)
        out.append((y, z, letter))
        y = z
    return out


def cyclic(r):
    return ("B"*r+"A"*r, "B"+"A"*r+"B"*(r-1), "AA"+"B"*r+"A"*(r-2))


def alternative(a, b, q, p, s, r):
    # Explicit lane offsets, independent of the production reader.
    U = q*b
    if r == s:
        words = cyclic(r)
        offsets = ([0]*(2*r), [1]*(r+1)+[0]*(r-1), [2]*2+[1]*(2*r-2))
    else:
        assert s*a > r*b
        words = ("B"*r+"A"*s, "A"*s+"B"*r, "B"*r+"A"*s)
        offsets = ([0]*(r+s), [1]*s+[0]*r, [1]*(r+s))
    rectangles = []
    for i, (word, lane) in enumerate(zip(words, offsets)):
        assert len(word) == len(lane) == s+r
        assert word.count('B') == r
        for j, (y, z, letter) in enumerate(timeline(word, a, b)):
            x = i*U+lane[j]
            end = x+(p*a if letter == "B" else q*b)
            assert 0 <= x < end <= 3*U+2 and 0 <= y < z <= s*a+r*b
            rectangles.append((x, end, y, z))
    for (x1, x2, y1, y2), (x3, x4, y3, y4) in combinations(rectangles, 2):
        assert max(x1, x3) >= min(x2, x4) or max(y1, y3) >= min(y2, y4)


def check(q, u, words):
    a, b, p = q*u+1, (q+1)*u+1, q+1
    s, r = words[0].count('A'), words[0].count('B')
    H, U = s*a+r*b, q*b
    W = 3*U+2
    assert p*a-q*b == 1 and 2*p < b
    assert max(q*((W-j*b)//a)+p*j for j in range(W//b+1)) == 3*p*q
    assert p*a*3*q*s+q*b*3*p*r == 3*p*q*H
    times = [timeline(w, a, b) for w in words]
    for joblist in times:
        assert joblist[-1][1] == H
        assert sum(l == 'B' for y, z, l in joblist) == r
        assert sum(l == 'A' for y, z, l in joblist) == s
    def active(y):
        return tuple(next(job for job in jobs if job[0] <= y < job[1]) for jobs in times)
    events = [y for jobs in times for y, z, letter in jobs]
    nonzero = sorted(set(events))
    assert all(sum(c == 'B' for x, z, c in active(y)) <= 2 for y in nonzero)
    ys = [2*a+b, 4*a, a+3*b, 3*a+2*b]
    rows = [active(y) for y in ys]
    assert [''.join(c for x, z, c in row) for row in rows] == ["BBA","ABB","BAB","BBA"]
    assert sorted(y for y in events if ys[0] < y <= ys[-1]) == [
        3*b, 4*a, 2*a+2*b, a+3*b, 4*a+b, 3*a+2*b]
    for j, i in enumerate((1, 2, 0)):
        assert rows[j][i] == rows[j+1][i]
        assert rows[j][i][2] == 'B'
        for k in (0, 1, 2):
            if i != k:
                assert rows[j][k][2] != rows[j+1][k][2]
    alternative(a, b, q, p, s, r)
    return W, H, a, b, 3*(q*s+p*r), ys


def main():
    print('unbalanced', check(4, 2, SMALL))
    print('balanced', check(5, 2, BALANCED))
    cases = 0
    for q in range(5, 32):
        for u in range(2, 7):
            check(q, u, BALANCED)
            cases += 1
            if q >= 7:
                check(q, u, tuple(head+tail for head, tail in zip(BALANCED, cyclic(q-5))))
                cases += 1
    print('checked', cases, 'balanced parameter choices with replacement layouts')


if __name__ == "__main__":
    main()
