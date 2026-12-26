"""Exact checks of the selector with dispersed prime frequencies."""
from fractions import Fraction
from json import dumps
from math import comb

from incidence import project
from trees import bits, demand
from verify_gates import direct_primes


def tiny():
    """Two independent OR_2 AND_2 switches and two three-bit majorities."""
    n = 14
    full = (1 << n)-1

    def oracle(x):
        active = [i for i in range(2) if any((x >> j & 3) == 3
                                             for j in (4*i, 4*i+2))]
        if len(active) != 1:
            return len(active)//2
        return int((x >> (8+3*active[0]) & 7).bit_count() >= 2)

    table = tuple(map(oracle, range(1 << n)))
    truth = [direct_primes(table, b) for b in (0, 1)]
    demand(len(truth[0]) == 40 and len(truth[1]) == 16, 'prime products')
    demand(sum(table) == (7 << (n-4)), 'bias')
    controls = [set(), *({i} for i in range(8))]
    prefixes = words = count = 0
    for control in controls:
        for pins in ((), (8,), (8, 9), (8, 11, 12), (9, 10, 11, 13)):
            mask = sum(1 << j for j in control | set(pins))
            free = tuple(bits(full ^ mask))
            # Include symmetric and very biased observations, in both orders.
            for one in sorted({0, mask, mask & 0x1555, mask & 0x2aaa}):
                zero = mask ^ one
                # Walk a fresh subcube in compact index order.
                sub = [one]
                for i in free:
                    sub += [x | i for x in sub]
                small = tuple(table[x] for x in sub)
                prefixes += 1
                words += len(small)
                for b in (0, 1):
                    hostile, friendly = (zero, one) if b else (one, zero)
                    compat = tuple(t & ~friendly for t in truth[b] if not t & hostile)
                    reduced = project(truth[b], hostile, friendly)
                    actual = {sum(i for j, i in enumerate(free) if x >> j & 1)
                              for x in direct_primes(small, b)}
                    demand(set(reduced) == actual, 'minimal projected rows')
                    for rows in (compat, reduced):
                        if not rows:
                            continue
                        for i in bits(255 & ~mask):
                            # At least one untouched group and untouched H.
                            limit = 1 if any(i & (15 << (4*(c//4))) for c in control) else 2
                            demand(limit*sum(bool(i & row) for row in rows) <= len(rows),
                                   'group frequency')
                            count += 1
    print(dumps(dict(case='tiny', n=n, selectors=2, negative=40, positive=16,
                     prefixes=prefixes, inputs=words, checks=count), sort_keys=True))


def interval(x):
    # Exact outward rounding to consecutive multiples of 10^(-8).
    m = (10**8*x.numerator)//x.denominator
    return [m, m+1]


def root(r, w, d, m, length):
    """Use literal support products and exact bias calculations at a larger root."""
    H = tuple(int(v >= (1 << d)-m) for v in range(1 << d))
    phi = Fraction(sum(H), len(H))
    q = phi**w
    p = 1-(1-q)**w
    alpha, beta = (len(direct_primes(H, b)) for b in (1, 0))
    A, B = w*alpha**w, (w*beta)**w
    mid = (length+1)//2
    U = comb(length, mid)
    positive = r*A*U+comb(r, 2)*A*A
    negative = B**r+r*(B**(r-1))*U
    freq_one = Fraction(A*comb(length-1, mid-1), positive)
    freq_zero = Fraction(B**(r-1)*comb(length-1, mid-1), negative)
    demand(min(freq_one, freq_zero) > Fraction(1, w), 'frequency comparison')
    # A switch is pivotal if no other switch and this data bit is 1,
    # or exactly one other switch and the corresponding majority is 0.
    control = ((1-p)**(r-1)+(r-1)*p*(1-p)**(r-2))/2
    max_inner = max(Fraction(sum(y != H[x ^ i] for x, y in enumerate(H)), len(H))
                    for i in bits(len(H)-1))
    switch = max_inner*phi**(w-1)*(1-q)**(w-1)*control
    mass = p*(1-p)**(r-1)
    data = mass*Fraction(comb(length-1, mid-1), 1 << (length-1))
    demand(data > switch, 'influence comparison')
    many = 1-(1-p)**r-r*mass
    bayes = sum(comb(r, j)*min(many+j*mass, 1-many-j*mass)
                for j in range(r+1))/(1 << r)
    print(dumps(dict(case='root', n=r*(w*w*d+length), r=r, w=w, m=m, d=d, L=length,
                     positive_bits=positive.bit_length(), negative_bits=negative.bit_length(),
                     frequency=[interval(freq_zero), interval(freq_one)],
                     switch_upper=interval(Fraction(1, w)), influence_data=interval(data),
                     influence_switch=interval(switch), p=interval(p), full_data_error=interval(bayes),
                     units=10**8), sort_keys=True))


if __name__ == '__main__':
    tiny()
    root(2, 20, 4, 13, 241)
    root(4, 32, 5, 27, 541)
    root(8, 64, 6, 58, 1201)
