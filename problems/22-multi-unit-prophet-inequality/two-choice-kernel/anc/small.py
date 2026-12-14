"""Hand-size certificates and the failed uncorrected comparison at 104."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path

# N, 10^5 h, 10^5 d, ordered indices, right endpoints and array values.
ROWS = [
    (3, 107106, 40135, [1, 2], [47414, 76278], [53519, 100000]),
    (4, 110268, 33384, [2, 1, 4, 3], [22851, 38815, 57434, 67636],
     [55826, 46052, 100000, 86141]),
    (5, 112126, 28256, [3, 2, 6, 1, 5, 4],
     [11001, 21176, 34232, 43562, 54158, 60827],
     [58109, 49799, 100000, 40461, 88539, 75004])
]


def require(test):
    if not test:
        raise ArithmeticError('invalid comparison')


def lines(m, table):
    values = {0: (table[0], 0)}
    for i in range(1, 2*m+1):
        take = 0 if i <= m else table[i-m]
        skip = table[0] if i == 1 else 2*table[0] if i == m+1 else table[i-1]
        values[i] = (table[i]-skip, skip-take)
    return values


def small(n, h, d, ids, right, heights):
    m = n-2
    D = 10**5
    require(sorted(ids) == list(range(1, 2*m+1)))
    require(len(right) == len(heights) == len(ids))
    require([0]+right+[D] == sorted([0]+right+[D]))
    T = {i: Q(y, D) for i, y in zip(ids, heights)}
    T[0] = Q(d, D)
    require(T[2*m] == 1 and 0 <= T[0] <= Q(1, 2) and all(0 <= y <= 1 for y in T.values()))
    f = lines(m, T)

    def integral(p, q, r):
        # Direct polynomial integration, independently of the tail formulas.
        return n*m*(m+1)*sum((-1)**j*comb(m-1, j)*(q**(j+2+r)-p**(j+2+r))/(j+2+r)
                             for j in range(m))

    mass, incoming = {}, dict.fromkeys(T, Q(0))
    incoming[2*m] = Q(h, D)
    excess = Q(0)
    p = Q(0)
    for i, u in zip(ids+[0], right+[D]):
        q = Q(u, D)
        a, b = f[i]
        for c, s in f.values():
            excess = max(excess, a-c+(b-s)*p, a-c+(b-s)*q)
        mass[i] = integral(p, q, 0)
        take = integral(p, q, 1)
        skip = mass[i]-take
        require(0 <= take <= mass[i])
        if i:
            require(mass[i] <= Q(5, 4))
            if i > m:
                incoming[i-m] += take
            if i in (1, m+1):
                incoming[0] += skip if i == 1 else 2*skip
            else:
                incoming[i-1] += skip
        p = q

    residual = max(abs(mass[i]-incoming[i]) for i in T)
    require(residual < Q(6, 100000) and excess < Q(12, 1000000))
    error = (2*m+1)*(residual+n*excess)
    require(error < Q(1, 1000))
    print('N', n, 'maximum balance residual', residual, 'maximum affine excess', excess)
    return 1/(Q(h, D)+error), 1/(Q(h, D)-error)


def corrected():
    data = Path(__file__).with_name('inputs.txt').read_text()
    changes = []
    D = 10**16
    for line in data.splitlines():
        n, h, d, *data = map(int, line.split())
        records = list(zip(*[iter(data)]*4))
        changed = {i: e for i, t, v, e in records if e}
        if changed:
            changes.append(n)
        if n == 104:
            require(changed == {201: 205660087876})
            j = next(i for i, r in enumerate(records) if r[0] == 35)
            require(records[j+1][0] == 201 and records[j][1] == 114594905970620)
            f = lines(n-2, {0: d, **{i: v for i, t, v, e in records}})
            a, b = f[201]
            c, s = f[35]
            excess = Q((a-c)*D+(b-s)*records[j][1], D*D)
            require(excess > Q(2, 10**5) and abs(excess-Q(changed[201], D)) < Q(3, 10**12))
            print('Uncorrected excess at 104', excess)
    require(104 in changes and len(changes) == 34)
    print('Horizons with a correction', len(changes))


if __name__ == '__main__':
    prev = Q(1)
    for row in ROWS:
        lo, hi = small(*row)
        require(prev-hi > Q(1, 250))
        print('Drop exceeds', (10**6*(prev-hi)).__floor__(), '/ 10^6')
        prev = lo
    corrected()
    print('All checks passed')
