"""Cubic recognition of two-row maps. Python 3.10+, standard library only.

The input to accepts is the row-major bit string (0 = mountain).
station_pair returns the two reflex corners of a successful cut.
All positions start at zero. Intervals exclude the right endpoint.
"""
from itertools import accumulate


def compass(bits):
    """Find the minority positions or return None on failure."""
    if len(bits) % 3 != 1 or any(c not in '01' for c in bits):
        return None
    n = (len(bits) + 2) // 3
    seam = bits[1:2*n-2:2] + bits[2*n-2]
    lower = bits[2*n-1:]
    result = []
    for i in range(n-1):
        four = bits[2*i] + seam[i+1] + lower[i] + seam[i]
        if four.count('1') % 2 == 0:
            return None
        rare = '1' if four.count('1') == 1 else '0'
        result.append('NESW'[four.index(rare)])
    return ''.join(result)


def boundary(word):
    """Encode both traversals, beginning at the near endpoint R."""
    right = True
    out = []
    for c in word:
        if c in 'NS':
            out.append(c)
        elif c in 'EW':
            out.append('C' if (c == 'E') == right else 'R')
            right = not right
        else:
            raise ValueError('expected N, E, S or W')
    leg = ''.join(out)
    return 'R' + leg + 'R' + leg[::-1].translate(str.maketrans('CR', 'RC'))


def prefixes(w):
    """Corner heights and signed ray sums at all slots."""
    height = list(accumulate((int(c == 'C') - int(c == 'R') for c in w), initial=0))
    charge = [0]
    for c, h in zip(w, height):
        v = int(c == 'N') - int(c == 'S')
        charge.append(charge[-1] + (v if h % 2 == 0 else -v))
    return height, charge


def square(m):
    return [bytearray(m+1) for _ in range(m+1)]


def caps(w, limit):
    """A on w and its reversal. The second chart uses reflected indices."""
    m = len(w)
    a, b = square(m), square(m)
    passes = ((w, *prefixes(w), a, b), (w[::-1], *prefixes(w[::-1]), b, a))
    for length in range(1, limit+1):
        for s, height, charge, tab, other in passes:
            for i in range(m-length+1):
                j = i + length
                if height[j] - height[i] != 1:
                    continue
                if length == 1:
                    tab[i][j] = 1                 # C
                    continue
                zero = charge[i] == charge[j]
                if s[j-1] in 'NS':
                    if tab[i][j-1]:               # x a
                        tab[i][j] = 1
                        continue
                    if zero and s[i] == s[j-1] and tab[i+1][j-1]:
                        tab[i][j] = 1             # a x a
                        continue
                for k in range(i+1, j-1):
                    if (s[k] == 'R' and charge[k+1] == charge[j]
                            and tab[i][k] and tab[k+1][j]):
                        tab[i][j] = 1             # x R y
                        break
                    if (s[j-1] == 'R' and charge[k] == charge[j-1]
                            and tab[i][k] and other[m-j+1][m-k]):
                        tab[i][j] = 1             # x reverse(y) R
                        break
                    if (s[i] == 'R' and zero and tab[k+1][j]
                            and other[m-k-1][m-i-1]):
                        tab[i][j] = 1             # R reverse(x) y
                        break
    return a, b


def analyze(word):
    """Return a successful cut and its charts, or None."""
    cycle = boundary(word)
    length = len(cycle)
    w = cycle + cycle
    m = len(w)
    a, b = caps(w, length)
    height, charge = prefixes(w)
    u, f = square(m), square(m)
    for i in range(m+1):
        u[i][i] = f[i][i] = 1
    for size in range(1, length+1):
        for i in range(m-size+1):
            j = i + size
            if height[i] != height[j]:
                continue
            if w[i] in 'NS':
                u[i][j], f[i][j] = u[i+1][j], f[i+1][j]
                # The same ray can also begin a cap, as in NCNR.
                if u[i][j] and f[i][j]:
                    continue
            for k in range(i+2, j+1):
                # First piece [i,k), remaining pieces [k,j).
                if w[k-1] == 'R':
                    if a[i][k-1] and u[k][j]:
                        u[i][j] = 1
                    if charge[i] == charge[k-1] and b[m-k+1][m-i] and f[k][j]:
                        f[i][j] = 1
                if w[i] == 'R':
                    if b[m-k][m-i-1] and u[k][j]:
                        u[i][j] = 1
                    if charge[i+1] == charge[k] and a[i+1][k] and f[k][j]:
                        f[i][j] = 1
                if f[i][j] and u[i][j]:
                    break
    for i in range(length):
        # The R at index zero is followed by a rightward traversal.
        if w[i] != 'R' or height[i+1] % 2 == 0:
            continue
        for k in range(i+1, i+length):
            if w[k] == 'R' and u[i+1][k] and f[k+1][i+length]:
                return (i,k), (w, a, b, u, f, height, charge)
    return None


def station_pair(word):
    """Two reflex positions modulo the perimeter, or None."""
    answer = analyze(word)
    if answer is None:
        return None
    (first, last), _ = answer
    return first, last % (2*len(word)+2)


def accepts(bits):
    word = compass(bits)
    return word is not None and station_pair(word) is not None


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bits', nargs='+')
    for arg in parser.parse_args().bits:
        decoded = compass(arg)
        if decoded is None:
            print(arg, 'reject (length, alphabet or parity)')
        else:
            pair = station_pair(decoded)
            print(arg, decoded or 'empty', 'reject' if pair is None else f'accept at {pair}')
