"""Count the unresolved pairs in the formal reduction, in both orders."""
from pathlib import Path
from hashlib import sha256

MODULUS = 10**15+37


def load(path):
    raw = path.read_bytes()
    if sha256(raw).hexdigest() != '132fd93a846f8e61ea0eb160ad61b01541cf3f6681193fdf88d75ac730899634':
        raise ValueError("rejection thresholds have changed")
    table = [tuple(map(int, line.split())) for line in raw.splitlines()]
    assert len(table) == 79
    first = 5
    for lo, hi, b in table:
        assert lo == first <= hi and 18 < b <= 125000
        first = hi + 1
    assert first == 2617
    return table


def by_capacity(table, limit):
    bounds = {k:b for lo,hi,b in table for k in range(lo,hi+1)}
    count = maxk = maxm = maxn = check = 0
    for k in range(5, limit+1):
        u = min(125000, bounds.get(k, 125000))-1
        if k > 625:
            u = min(u, (625*k-1)//(k-625))
        a = max(18, k//44+1, (k-640)//8+1)
        b = max(57, k//8+1)
        for left, right in [(a,min(56,u)), (b,u)]:
            if left > right:
                continue
            n = right+1-left
            count += n
            maxk, maxm, maxn = k, max(maxm,right), max(maxn,k+right)
            check += (k*k+13)*(n*(left+right)//2+7*n)
    return count, maxk, maxm, maxn, check % MODULUS


def by_rejections(table, limit):
    # Going from M to M+1 removes precisely the capacities whose
    # prescribed threshold B(k) has just been reached. At
    # fixed M the other conditions give an exclusive upper bound.
    blocked = {}
    for a, b, height in table:
        blocked[height] = blocked.get(height,0) | ((1 << (b+1))-(1 << a))
    pool = (1 << (limit+1))-(1 << 5)
    count = maxk = maxm = maxn = check = 0
    squares = [0]
    for i in range(limit+1):
        squares.append(squares[-1]+i*i+13)
    for m in range(18,125000):
        pool &= ~blocked.get(m,0)
        bound = min(44*m,8*m+(640 if m < 57 else 0),limit+1)
        if m > 625:
            bound = min(bound, (625*m+(m-625)-1)//(m-625))
        eligible = pool & ((1 << bound)-1)
        if eligible:
            k = eligible.bit_length()-1
            count += eligible.bit_count()
            maxk, maxm, maxn = max(maxk,k), m, max(maxn,k+m)
            while eligible:
                low = (eligible & -eligible).bit_length()-1
                next_bit = eligible+(1 << low)
                high = (next_bit & -next_bit).bit_length()-1
                check += (m+7)*(squares[high]-squares[low])
                eligible &= next_bit
    return count, maxk, maxm, maxn, check % MODULUS


def check():
    table = load(Path(__file__).with_name("bounds.txt"))
    for limit, want in [(5623,12743538),(1499,11321285)]:
        row = by_capacity(table,limit)
        assert row == by_rejections(table,limit)
        assert row[:4] == (want, limit, 23602, 24244)
        print("Pairs, largest k, M and N, checksum", *row)
    print("Removed", by_capacity(table,5623)[0]-by_capacity(table,1499)[0])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("please enable assertions")
    check()
