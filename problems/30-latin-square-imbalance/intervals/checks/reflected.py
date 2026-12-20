"""One trace orbit at q=81, a direct check at eligible order 544480.

The selected type shifts are 1 and -1. The example uses a short
fixed list in place of the asymptotic averaging statement.
"""
from twelve import distance

Q, T = 81, 83
PERIOD = Q**2-1
N = T*PERIOD
WIDTHS = (20, 18, 1, 1)
LEVELS = (1147, 1146, 1147, 999)


def alphabet():
    # X^8 = X^3+1.  The powers certify that X has order 6560.
    start = (1,)+(0,)*7
    x, powers = start, []
    for _ in range(PERIOD):
        powers.append(x)
        y = x[-1:]+x[:-1]
        x = y[:3]+((y[3]+y[0]) % 3,)+y[4:]
    index = {v: i for i, v in enumerate(powers)}
    assert x == start and len(index) == PERIOD
    result = []
    for ell in range(PERIOD):
        r = ell+(Q+1)//2
        a, b = powers[r % PERIOD], powers[(r*Q) % PERIOD]
        digit = tuple((u+v) % 3 for u, v in zip(a, b))
        if ell % (Q+1) == 0:
            assert digit == (0,)*8
            result.append(None)
        else:
            out, check = divmod(index[digit], Q+1)
            assert check == 0 and 0 <= out < Q-1
            result.append(out)
    return result


def zero_labels():
    # A coset index is the exponent modulo 16. Opposite cosets
    # are eight apart. Each pair gets equal rank sums.
    groups = [(0, 4, 5), (1, 2, 6), (3, 10, 11), (7, 8, 9)]
    labels = [None]*(Q-1)
    for block in range(4):
        for i, group in enumerate(groups):
            coset = 2*block+i//2+8*(i % 2)
            for j, x in enumerate(group+(12+i, 19-i)):
                labels[coset+16*j] = 20*block+x
    assert sorted(labels) == list(range(Q-1))
    for i in range(8):
        assert sum(labels[i::16]) == sum(labels[i+8::16])
    return labels


def type_order(level):
    # Twenty valleys 0..19. Finish with the peak 82, and put
    # all unused entries along the final decreasing segment.
    count = 20
    peaks = list(range(count, 2*count-1))+[T-1]
    extra = level+sum(range(count))-sum(peaks)
    for i in reversed(range(count-1)):
        add = min(extra, peaks[i+1]-peaks[i]-1)
        peaks[i] += add
        extra -= add
    assert extra == 0
    p = [x for i in range(count) for x in (i, peaks[i])]
    p += sorted(set(range(T))-set(p), reverse=True)
    assert sorted(p) == list(range(T))
    assert distance(p, 1) == 2*level
    return p


def permutation():
    tr = alphabet()
    zero = zero_labels()
    center = Q*T*sum(WIDTHS)
    result = [-1]*N
    orders = list(map(type_order, LEVELS))
    blocks = []
    start = 0
    for order, width in zip(orders, WIDTHS):
        blocks += [(start, Q*width, order)]*width
        start += Q*T*width
    assert start == center
    count = {s: 0 for s, w, p in blocks}
    for ell in range(PERIOD):
        if tr[ell] is None:
            for i in range(T):
                result[ell*T+i] = center+(Q-1)*i+zero[ell//(Q+1)]
        elif tr[ell] % 16 < 8:
            j = tr[ell]//16*8+tr[ell] % 16
            start, w, order = blocks[j]
            delta = count[start]
            count[start] += 1
            assert delta < w
            for i in range(T):
                left = start+w*order[i]
                x = ell*T+i
                result[x] = left+delta
                result[(x+N//2) % N] = N-left-w+delta
    assert sorted(result) == list(range(N))
    return result


def check():
    V = sum(m**3 for m in WIDTHS)
    assert 12*Q*sum(m**3*z for m, z in zip(WIDTHS, LEVELS)) == (
        2*Q*V*T*T+N+4-T*T*(Q-1)**2//2)
    p = permutation()
    assert N == 544480 and N % 3 == 1
    high = (N*(N+1)+4)//3
    # Two carries and both signs, including near the midpoint.
    total = 0
    for r in (1, 2, 40, 80, 83, 997, 3278):
        assert r % (Q+1) and (r+1) % (Q+1)
        for h in (1, T-1):
            s = r*T+h
            actual = distance(p, s)
            assert actual == high, (s, actual, high)
            total += 1
    opposite = distance(p, N//2)
    assert opposite > high
    print(f"n={N}, {total} direct checks at {high}, antipode {opposite}")


if __name__ == "__main__":
    check()
