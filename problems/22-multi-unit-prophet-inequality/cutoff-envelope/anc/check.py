"""Check the complete finite supporting-line witness with integer arithmetic."""
from pathlib import Path
from fractions import Fraction as F

S, T = 10**12, 10**6


def check(rows, M, threshold):
    def require(test, msg):
        if not test:
            raise ValueError(msg)

    records = [(0, 0, 0, 0), (1, 0, S, 0)]
    used = set()
    for i, row in enumerate(rows, 2):
        k, b, a, d, t, x, C = row
        require(1 <= k <= 6 and 1 <= b < M, ("budget", i))
        require(0 <= a < i and 0 <= d < i, ("child", i))
        j, h, u, A = records[a]
        l, f, v, B = records[d]
        require(a == 0 or (a != 1 and j == k-1 and h == b), ("selection", i))
        require(d == 0 or (d == 1 and b == 1) or
                (d > 1 and l == k and f == b-1), ("rejection", i))
        require(0 <= t <= T and u <= x <= v and C >= 0, ("domain", i))
        require(T*(x-u) <= 19*t*(v-x), ("slope", i))
        require((20*C-A-19*(B+x))*T**M >= 19*(v-x)*t**M, ("intercept", i))
        records.append((k, b, x, C))
        used.update((a, d))
    require(used == set(range(len(records)-1)), "unused row")
    k, b, x, C = records[-1]
    if M == 158:
        require((k, b) == (2, 32), "root")
        require(len(rows) == 560, "length")
        require((x, C) == (495193451617, 15494616815857), "last line")
        gain = F(b*x-C,S)
        require(gain == F(351573635887,S) > F(351,1000), "gain")
        return gain
    require((k, b) == (6, M-1), "root")
    gain = F((M-1)*x-C,S)
    require(gain > 0 and gain**2 > threshold**2*F(M,20), "gain")
    require(F(14367,100000)**2*108*F(3141,1000)>7, "comparison")
    return gain


def load(path):
    return [list(map(int, row.split())) for row in
            Path(__file__).with_name(path).read_text().splitlines()]


if __name__ == "__main__":
    for M, name, target in [(32, "lines.txt", F(14367,100000)),
                            (34, "lines34.txt", F(143724,10**6)),
                            (158, "lines158.txt", None)]:
        rows = load(name)
        print("Checked",len(rows),"rows. Payoff lower bound", check(rows, M, target))
        if M != 158:
            print("Scaled payoff above",target)
        else:
            print("Unscaled payoff above 351/1000 at 2 selections and 158 rejections")
        for field, value in [(0,1),(1,1),(2,len(rows)+2),(3,1),(4,T+1),(5,S),(6,0)]:
            damaged = rows[:-1]+[list(rows[-1])]
            damaged[-1][field] = value
            try:
                check(damaged, M, target)
            except ValueError:
                continue
            raise ArithmeticError("modified witness passed")
        print("Rejected all seven modified records")
