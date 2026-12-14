"""Construct the two quadratic comparison functions by integer arithmetic."""

D = 1024
S = 10**6
W = (D * S)**2
KNOTS = 320


def shift(n):
    """Largest z in units 1/S below 8 passing the power test."""
    if n == 0:
        return 0

    def safe(z):
        return n * (256*S + z)**128 <= D * (256*S - z)**128

    l, h = 0, 8*S
    assert safe(l) and not safe(h)
    while h > l+1:
        mid = (l+h)//2
        if safe(mid):
            l = mid
        else:
            h = mid
    return l


def price(n, v):
    z = shift(n)
    U = D*S - (S+z)*n
    assert U >= 0
    q = max(0, U**2 - v)
    cost = q * (23*W + 25*q)
    step = (cost + 10*D*W - 1)//(10*D*W)
    return z, step


def steps():
    A = B = 0
    for i in range(KNOTS + 1):
        z, a = price(max(0, i-6), A)
        w, b = price(max(0, i-4), B-A)
        b = max(a, b)
        if i == KNOTS:
            assert a == b == 0
            assert B*2000 <= 727*W
        yield i, z, w, a, b
        A += a
        B += b


def source():
    values = list(steps())
    result = ['import Prophet58.PairGrid',
              '', '/-! Exact slopes for the two-choice tail bound. -/', '',
              'namespace Prophet58.Pair', '',
              'def pieces : List Piece := [']
    result.append(',\n'.join(f'  ⟨{i}, {z}, {w}, {a}, {b}⟩'
                               for i, z, w, a, b in values))
    result[-1] += ']'
    result.extend(['', 'set_option maxRecDepth 8192 in',
                   'set_option maxHeartbeats 2000000 in',
                   'theorem pieces_checked : validate 0 0 0 pieces = true := by',
                   '  decide +kernel', '', 'end Prophet58.Pair'])
    return '\n'.join(result)


if __name__ == '__main__':
    print(source())
