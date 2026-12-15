"""An independent finite proof using all raw affine functions.

No line corrections, local jump tests or tolerance budgets from check.py
are used. The two beta masses are binomial distribution functions. The
common denominator for them is D**n. Gap comparisons use exact fractions.
"""
from fractions import Fraction
from math import comb
from pathlib import Path

D = 10**16


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def cdf(n, k, p):
    """Numerator for Pr[Bin(n,p/D) <= k] in units 1/D**n."""
    return (D-p)**(n-k)*sum(comb(n, j)*p**j*(D-p)**(k-j) for j in range(k+1))


def decode(raw):
    n, h, f, *data = map(int, raw.split())
    m = n-3
    require(1 <= m <= 212 and len(data) == 12*m, 'bad dimensions')
    require(h > 0 and f >= 0, 'bad normalization')
    slots = [(i, j) for i in range(1, 4) for j in range(1, m+1)]
    labels, endpoints = [], [0]
    values = {(j, 0): j*f for j in range(1, 4)}
    for tag, p, v in zip(data[::4], data[1::4], data[2::4]):
        require(1 <= tag <= len(slots) and endpoints[-1] <= p <= D, 'bad index')
        cell = slots[tag-1]
        values[cell] = v
        labels.append(cell)
        endpoints.append(p)
    require(sorted(labels) == slots and values[3, m] == D, 'incomplete table')
    labels.append((0, 0))
    endpoints.append(D)
    return n, h, labels, endpoints, values


def bound(raw):
    n, h, order, endpoints, values = decode(raw)
    m = n-3
    scale = D**n
    # The columns are cell identifiers. The final column is a single
    # variable standing for the common forced line per remaining slot.
    forced = (0, 0)
    values[forced] = values[1, 0]
    balance = dict.fromkeys(order, 0)
    balance[3, m] = -h*D**(n-1)
    tails = [(n*D*cdf(n-1, 2, p), 3*cdf(n, 3, p)) for p in endpoints]
    lines, masses = [], []
    for i, (j, b) in enumerate(order):
        w = tails[i][0]-tails[i+1][0]
        x = tails[i][1]-tails[i+1][1]
        require(0 <= x <= w, 'invalid first moment')
        masses.append(w)
        balance[j, b] += w
        if b == 0:
            lines.append((D*values[forced], 0))
            continue
        if b > 1:
            balance[j, b-1] -= w-x
        else:
            balance[forced] -= j*(w-x)
        if j > 1:
            balance[j-1, b] -= x
        take = values[j-1, b] if j > 1 else 0
        skip = values[j, b-1]
        lines.append((D*(values[j, b]-skip), skip-take))
    require(sum(masses) == n*scale, 'supply not conserved')
    # Minimize over every raw line at every knot. On each closed
    # interval the loss of its assigned line is convex.
    roof = [min(a+b*p for a, b in lines) for p in endpoints]
    bare, loss = 0, 0
    for i, (a, b) in enumerate(lines):
        left, right = endpoints[i:i+2]
        gap = max(a+b*left-roof[i], a+b*right-roof[i+1])
        loss += masses[i]*gap
        bare += masses[i]*a+D*b*(tails[i][1]-tails[i+1][1])
    require(bare == h*D*scale+D*sum(v*values[t] for t, v in balance.items()),
            'primal and dual sums disagree')
    lower = Fraction(bare-loss, D*D*scale)
    upper = Fraction(h, D)+Fraction(sum(max(0, v) for v in balance.values()), scale)
    require(1 < lower <= upper, 'invalid reciprocal bounds')
    return n, 1/upper, 1/lower


def run(path):
    records = path.read_text().splitlines()
    require(len(records) == 212, 'missing horizon')
    past = (Fraction(1), Fraction(1))
    least = []
    pairs = 0
    for k, raw in enumerate(records, 4):
        n, lo, hi = bound(raw)
        require(n == k, 'unexpected horizon')
        pairs += (3*(n-3)+1)*(3*(n-3)+2)
        t = n-1
        a, b = t*(t-2)*(past[0]-hi), t*(t-2)*(past[1]-lo)
        require(a > Fraction(1, 8), 'failed strengthened finite comparison')
        if t == 3:
            require(b < Fraction(127, 1000), 'initial upper estimate')
        least.append((a, b, t))
        past = lo, hi
    a, b, t = min(least)
    print('Checked horizon pairs', len(least), 'raw line evaluations', pairs)
    print('Smallest certified scaled lower bound occurs at T =', t)
    print('Scaled gap there lies between', (a*10**12).__floor__(), 'and',
          (b*10**12).__ceil__(), 'in units of 10^-12')
    print('All scaled gaps exceed 1/8 and the first is below 127/1000')


if __name__ == '__main__':
    run(Path(__file__).with_name('inputs.txt'))
