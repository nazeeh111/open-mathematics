"""Direct binary-row control for the even-half palindrome equivalence."""
from collections import defaultdict


def reverse(x, n):
    return int(f'{x:0{n}b}'[::-1], 2)


def check(n):
    m = n//2
    groups = defaultdict(list)
    for a in range(1 << (n-1)):  # normalize the final entry of each row
        lags = tuple(n-k-2*((a^(a>>k)) % (1 << (n-k))).bit_count()
                     for k in range(1,n))
        groups[lags].append(a)
    pairs = palindromes = 0
    for lags, rows in groups.items():
        for a in rows:
            for b in groups.get(tuple(-v for v in lags), ()):
                pairs += 1
                s, t = a^b, a^reverse(b,n)  # complements of the agreement indicators
                fa, fb, ds, dt = ((x^(x>>m)) % (1<<m) for x in (a,b,s,t))
                assert (fa == reverse(fa,m)) == (ds == dt == 0) == (fb == reverse(fb,m))
                if not (ds or dt):
                    palindromes += 1
                    assert n%8 == 0 and fa == fb and 2*fa.bit_count() == m
    return n,pairs,palindromes


if __name__ == '__main__':
    for length in (4,8,12,16):
        print(*check(length))
