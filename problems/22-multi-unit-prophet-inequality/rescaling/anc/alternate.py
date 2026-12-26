"""Independent checks using rational functions and a sweep in M."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
from sys import argv

S = 1000000


def rows(path):
    for line in path.read_text().splitlines():
        result = tuple(int(entry) for entry in line.split())
        assert min(result) >= 0
        yield result


def bounds(directory):
    data = {}
    for index, lo, hi, R, J, cap, j, mu, y, z in rows(directory / 'tables.txt'):
        assert index not in data and 0 < lo <= hi <= cap**2 and R and J and mu
        data[index] = lo, hi, Q(2*J+1, 2*R), Q(1+2*cap, 125000), j, Q(mu, 10**14), Q(y, S), Q(z, S)
    assert set(data) == set(range(26))
    used = set()
    limits = {}
    margins = []
    for number, item in enumerate(rows(directory / 'bands.txt'), 1):
        idx, low, high, B, cap, room, *tail = item
        L, U, radius, allowance, j, mu, A, lift = data[idx]
        used.add(idx)
        w = tail.pop(1)
        eps, rho, d, e, s, h, c, r, f = (Q(t, S) for t in tail)
        assert L <= low <= high <= U and 2000 <= B <= 56000 and cap**2 >= high
        assert 0 < eps < 1 and Q(10, 27)**w <= eps
        assert 0 < rho <= 1-eps*(1+w)
        assert cap*radius <= room*rho and Q(room+1, B) <= eps+allowance
        assert Q(cap, B) <= d <= 1 and h*h <= Q(1, high)
        assert s*s <= Q(B, B+high) and e*e <= Q(B, high*(B+high))
        target = Q('0.15265') + Q('0.1175')*e - Q('.015')*e*e - e*d/10 - Q('.103')*d*d
        assert c <= s*target and r >= 1-h*c
        assert 1 <= j < B
        # The common factorial cancels in a ratio of binomial coefficients.
        ratio = Q(comb(low+j, j+1), comb(B, j+1))
        ratio *= Q(B, low)**(j+1)
        assert mu * ratio / (1-eps)**j <= f
        certified = c - (A + lift/B + r*f)/rho
        assert certified >= Q(1, 10000)
        margins.append((certified, number))
        for k in range(low, high+1):
            assert k not in limits
            limits[k] = B
    assert set(limits) == set(range(5, 2617)) and used == set(data)
    assert len(margins) == 79
    print("Minimum margin and row", *min(margins))
    return limits


def sweep(limits):
    # Maintain occupied disjoint capacity runs for every M.
    by_time = {}
    for k, b in limits.items():
        by_time.setdefault(b, []).append(k)
    runs = []
    full = rest = 0
    last = longest = largest = (0, 0)
    for M in range(13, 125000):
        if M in by_time:
            runs.extend((k, k) for k in by_time[M])
            merged = []
            for a, b in sorted(runs):
                if merged and a == merged[-1][1]+1:
                    merged[-1] = merged[-1][0], b
                else:
                    merged.append((a, b))
            runs = merged
        cap = min(44*M, 8*M + 640*(M < 57))-1
        if M > 2500:
            cap = min(cap, (2500*M-1)//(M-2500))
        assert cap >= 5
        full += cap-4
        candidates = [(5, cap)]
        for a, b in runs:
            new = []
            for x, y in candidates:
                if x < a:
                    new.append((x, min(y, a-1)))
                if b < y:
                    new.append((max(x, b+1), y))
            candidates = new
        for x, y in candidates:
            assert 5 <= x <= y <= cap
            rest += y-x+1
            last = max(last, (M, y))
            longest = max(longest, (M+y, y))
            largest = max(largest, (y, M))
    assert full == 373891935 and rest == 145319847
    assert last == (55999, 2616) and longest == (58615, 2616)
    assert largest == (22495, 2812)
    print("Original set, remaining set and difference", full, rest, full-rest)
    print("Maximal (M,k), (N,k) and (k,M)", last, longest, largest)
    assert full-rest == 228572088


if __name__ == "__main__":
    if len(argv) != 1 or not __debug__:
        raise SystemExit("Use python3 -I -B alternate.py")
    sweep(bounds(Path(__file__).resolve().parent))
