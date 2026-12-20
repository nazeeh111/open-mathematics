"""Integer cross-checks for the real array and interval ordering."""
from itertools import product
from random import Random
from latin import directions, points, det, prime
from collections import Counter


def grid():
    # 54*s^2 times J(t)-1/6, with t on the 3s-grid.
    checked = 0
    rng = Random(741)
    for s in (5, 7, 11, 13, 17, 23, 29):
        order = rng.sample(range(1, s), s-1)
        for x, y in product(points, repeat=2):
            differences = [(det(x, j)-det(y, j)) % 3 for j in directions]
            assert differences.count(0) == (4 if x == y else 1)
            for d in range(s):
                if x == y and d == 0:
                    continue
                total = 0
                for a in differences:
                    for v in order:
                        h = (a*s+3*d*v) % (3*s)
                        total += 6*h*(3*s-h)-9*s*s
                assert total == (36*s*(s-1) if x == y else 0)
                checked += 1
    print('four-direction grid sums', checked)


def signs():
    checked = ties = 0
    for m in (3, 5, 9, 15, 21, 89, 165, 195, 357, 399):
        def saw(x):
            return 2*(x % m)-m if x % m else 0
        def g(x):
            z = x % m
            return (z > 0)-2*(2*z > m)
        inv = pow(2, -1, m)
        for a, b in product(range(m), repeat=2):
            x, y = min(a, m-a), min(b, m-b)
            c = (x > y)-(x < y)
            ties += x == y
            assert c == g((a+b)*inv)*g((a-b)*inv)
            if x:
                assert m*c+m-4*x == g(a)*(saw(b-a)-saw(b+a))
            checked += 1
    print('fold comparisons', checked, 'ties', ties)


def chunks():
    rng = Random(733)
    tests = 0
    for s in range(5, 160):
        if not prime(s):
            continue
        widths = [rng.choice([179, 181, 191, 193, 197]) for _ in range(s-1)]
        for K in range(1, s+1):
            b = max(1, (s-1)//K)
            full, tail = [], []
            for p, c in Counter(widths).items():
                full.extend([p]*b for _ in range(c//b))
                if c % b:
                    tail.append([p]*(c % b))
            rng.shuffle(full)
            assert len(full) <= 3*K and b*K <= s
            assert Counter(t for block in full+tail for t in block) == Counter(widths)
            if K == s:
                assert b == 1 and not tail
            tests += 1
    print('chunk sizes', tests)


def slots():
    # Multiplicities in a zero column and the independent grid bijection.
    tests = 0
    for s in [5, 7, 11, 13, 17]:
        for v, w in product(range(1, s), repeat=2):
            if v == w:
                continue
            pairs = {((u*v+z) % s, (u*w+z) % s)
                     for u in range(s) for z in range(s)}
            assert len(pairs) == s*s
            tests += 1
        for e in directions:
            m = Counter(det(x, e) for x in points[1:])
            assert [m[i] for i in range(3)] == [2, 3, 3]
            for x in points:
                q = det(x, e)
                assert len({(min(t, 3*s-t), 2*t > 3*s)
                            for t in ((q*s+3*u) % (3*s) for u in range(s))}) == s
    print('cross-block bijections', tests)


if __name__ == '__main__':
    grid()
    signs()
    chunks()
    slots()
