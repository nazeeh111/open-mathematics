"""Exact replay of the finite four-choice horizons.

The data are decimal integers. Only the Python standard library is needed.
The proof in the manuscript and the Lean checker apply to any data
satisfying these inequalities.
"""
from fractions import Fraction as Q
from pathlib import Path

D = 10**16


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def read(path):
    for line in path.read_text().splitlines():
        fields = [int(x) for x in line.split()]
        n, h, d = fields[:3]
        require(len(fields) == 3+16*(n-4), 'row length')
        entries = [tuple(fields[i:i+4]) for i in range(3, len(fields), 4)]
        yield n, h, d, entries


def examine(n, h, d, entries):
    M = n-4
    require(5 <= n <= 119, 'horizon range')
    require(D <= h and 2*h <= 3*D, 'reciprocal target')
    require(0 <= 4*d <= D, 'forced line')
    order = [j for j, _, _, _ in entries]
    require([i for i in order if i <= M] == list(range(M, 0, -1)), 'one-slot order')
    require([i for i in order if 2*M >= i > M] == list(range(2*M, M, -1)), 'two-slot order')
    require([i for i in order if 3*M >= i > 2*M] == list(range(3*M, 2*M, -1)), 'three-slot order')
    require([i for i in order if i > 3*M] == list(range(4*M, 3*M, -1)), 'four-slot order')
    V = {j: v for j, _, v, _ in entries}
    require(V[4*M] == D, 'normalization')
    require(all(0 <= e <= v <= D for _, _, v, e in entries), 'height range')
    loss = sum(e for _, _, _, e in entries)
    require(25*n*n*loss <= 6*D, 'line correction budget')

    # Each flow coordinate is an integer in units of 1/(6*D^n).
    scale = 6*D**n

    def tails(p):
        t = D-p
        b = t**M
        # Expansion in powers of the probability p.
        u = 6*D**3+6*M*p*D**2+3*M*(M+1)*p*p*D+M*(M+1)*(M+2)*p**3
        return n*D*b*u, b*(4*D*u+M*(M+1)*(M+2)*(M+3)*p**4)

    heights = {}
    incoming = {a: 0 for a in [*order, 0]}
    incoming[4*M] = 6*h*D**(n-1)
    left = 0
    initial = tails(left)
    previous = None
    jump = 0
    for i, p, v, e in entries+[(0, D, d, 0)]:
        require(left <= p <= D, 'interval order')
        upper = tails(p)
        mass = initial[0]-upper[0]
        take = initial[1]-upper[1]
        require(0 <= take <= mass, 'label moments')
        heights[i] = mass
        if i == 0:
            A, B = 0, 0
        else:
            require(4*mass <= 5*scale, 'interval mass')
            A = 0 if i <= M else V[i-M]
            B = d if i == 1 else 2*d if i == M+1 else 3*d if i == 2*M+1 else 4*d if i == 3*M+1 else V[i-1]
            if i > M:
                incoming[i-M] += take
            if i in (1, M+1, 2*M+1, 3*M+1):
                incoming[0] += (1+(i-1)//M)*(mass-take)
            else:
                incoming[i-1] += mass-take
        # The corrected affine function has numerator a + b*p/D
        # when point, heights and intercept are in units of 1/D.
        a, b = v-e-B, B-A
        if previous is not None:
            c, s = previous
            jump = max(jump, (c-a)*D, abs((c-a)*D+(s-b)*left), (a+b-c-s)*D)
        initial, left, previous = upper, p, (a, b)
    require(10**12*jump <= 3*D*D, 'adjacent affine comparison')
    residual = max(abs(heights[i]-incoming[i]) for i in heights)
    require(10**10*residual <= scale, 'flow residual')
    return (Q(residual, scale), Q(jump, D**2), Q(n*n*loss, D))


def run(path):
    entries = list(read(path))
    require([x[0] for x in entries] == list(range(5, 120)), 'missing horizon')
    result, intervals, gaps = [], [], []
    for n, h, d, rows in entries:
        result.append((n, *examine(n, h, d, rows)))
        cells = 4*(n-4)+1
        toll = Q(cells, 10**10)
        shift = Q(3*cells*n, 10**12)
        cut = Q(3, 10)
        delta = 304
        require(n*n*toll <= Q(1, 1000), 'upper error')
        require(n*n*(toll+shift)+cut <= Q(delta, 1000), 'lower error')
        upper = Q(h, D)+Q(1, 1000*n*n)
        lower = Q(h, D)-Q(delta, 1000*n*n)
        if intervals:
            step = Q(n*n*(h-intervals[-1][1]), D)
            require(step >= Q(39, 100), 'spacing')
            gap = 1/intervals[-1][3] - 1/lower
            require(gap > Q(1, 16*(n-1)*(n-4)), 'prophet gap')
            gaps.append((n, step))
        else:
            require(100*h >= 103*D, 'first center')
            require(1-1/lower > Q(1, 64), 'first step')
            require(4*(1-1/upper) < Q(1, 8), 'first upper bound')
        intervals.append((n, h, lower, upper))
    print('Verified horizons', entries[0][0], 'through', entries[-1][0])
    print('Interior intervals', sum(len(x[3]) for x in entries))
    for j, name in enumerate(('absolute balance residual', 'one-sided jump',
                              'scaled correction sum'), 1):
        n, value = max(((r[0], r[j]) for r in result), key=lambda t: t[1])
        print('Maximum', name, 'at', n, 'is at most', (value*10**15).__ceil__(), '/ 10^15')
    n, value = min(gaps, key=lambda t: t[1])
    print('Minimum scaled spacing at', n, 'is', value)
    print('Strict comparisons', 1+len(gaps))
    print('All checks passed')


if __name__ == '__main__':
    run(Path(__file__).with_name('inputs.txt'))
