"""Exact replay of the moderate two-choice horizons.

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
        require(len(fields) == 3+8*(n-2), 'row length')
        entries = [tuple(fields[i:i+4]) for i in range(3, len(fields), 4)]
        yield n, h, d, entries


def examine(n, h, d, entries):
    M = n-2
    require(5 <= n <= 255, 'horizon range')
    require(D <= h and 2*h <= 3*D, 'reciprocal target')
    require(0 <= 2*d <= D, 'forced line')
    order = [j for j, _, _, _ in entries]
    require([i for i in order if i <= M] == list(range(M, 0, -1)), 'one-slot order')
    require([i for i in order if i > M] == list(range(2*M, M, -1)), 'two-slot order')
    V = {j: v for j, _, v, _ in entries}
    require(V[2*M] == D, 'normalization')
    require(all(0 <= e <= v <= D for _, _, v, e in entries), 'height range')
    loss = sum(e for _, _, _, e in entries)
    require(100*n*n*loss <= 23*D, 'line correction budget')

    # Each flow coordinate is an integer in units of D^(-n).
    scale = D**n

    def tails(p):
        t = D-p
        b = t**M
        # Expansion in powers of the complementary probability.
        return (n*D*b*((M+1)*D-M*t),
                b*((M+2)*(M+1)*D*D-2*M*(M+2)*D*t+M*(M+1)*t*t))

    heights = {}
    incoming = {a: 0 for a in [*order, 0]}
    incoming[2*M] = h*D**(n-1)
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
            B = d if i == 1 else 2*d if i == M+1 else V[i-1]
            if i > M:
                incoming[i-M] += take
            if i in (1, M+1):
                incoming[0] += (1 if i == 1 else 2)*(mass-take)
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
    require([x[0] for x in entries] == list(range(5, 256)), 'missing horizon')
    result, intervals, gaps = [], [], []
    for n, h, d, rows in entries:
        result.append((n, *examine(n, h, d, rows)))
        upper = Q(h, D)+Q(1, 100*n*n)
        lower = Q(h, D)-Q(33, 100*n*n)
        if intervals:
            step = Q(n*n*(h-intervals[-1][1]), D)
            require(step >= Q(38, 100), 'spacing')
            gap = 1/intervals[-1][3] - 1/lower
            require(gap > Q(1, 200*n*n), 'prophet gap')
            gaps.append((n, step))
        intervals.append((n, h, lower, upper))
    print('Verified horizons', entries[0][0], 'through', entries[-1][0])
    print('Interior intervals', sum(len(x[3]) for x in entries))
    for j, name in enumerate(('absolute balance residual', 'one-sided jump',
                              'scaled correction sum'), 1):
        n, value = max(((r[0], r[j]) for r in result), key=lambda t: t[1])
        print('Maximum', name, 'at', n, 'is at most', (value*10**15).__ceil__(), '/ 10^15')
    n, value = min(gaps, key=lambda t: t[1])
    print('Minimum scaled spacing at', n, 'is', value)
    print('Strict comparisons', len(gaps))
    print('All checks passed')


if __name__ == '__main__':
    run(Path(__file__).with_name('inputs.txt'))
