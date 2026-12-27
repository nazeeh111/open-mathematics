"""A virtual comparison in which a third position is still unpaid.

Prices are integer logarithms. This tests the accounting argument with a
formal comparison tree, independently of the learner and the raw example.
The price of B is varied while the two measurements and the final
available margin stay the same.
"""
from itertools import product
import json


def require(ok, why):
    if not ok:
        raise ValueError(why)


# Data in order G,A,B,C,H,K,F,L, followed by four address bits.
G, A, B, C, H, K, F, L = range(8)
U = {A, B, C}
J = {H, K}
SUPPORT = {3: (G, A, B), 5: (G, B, C), 6: (H, K, B),
           9: (H, K, F), 10: (F,), 12: (L,)}


def majority(a, b, c):
    return int(a+b+c >= 2)


def answer(i, x):
    if i.bit_count() != 2:
        return int(i.bit_count() > 2)
    return {3: majority(x[G], x[A], x[B]), 5: majority(x[G], x[B], x[C]),
            6: x[H] & (x[K] | x[B]), 9: x[H] | (x[K] & x[F]),
            10: x[F], 12: x[L]}[i]


def comparison(i, x):
    # At the two exterior words the first four tests differ.
    path = [A, C]
    if x[A] == x[C]:
        path.extend([L if x[A] else F, B])
    path.extend(range(8, 12))
    path.extend(j for j in SUPPORT.get(i, ()) if j not in path)
    # Controls predict zero.
    copy = [x[j] if j in path else 0 for j in range(8)]
    return tuple(path), answer(i, copy)


def charge(trace, e):
    return sum(e[j] for j in trace if j < 8)


def measurement(address, b, frozen):
    total = 0
    for h, k in product((0, 1), repeat=2):
        x = [b]*8
        x[G], x[H], x[K] = 1-b, h, k
        seq, result = comparison(address, x)
        require(seq[:len(frozen)] == frozen, 'lost a frozen prefix')
        total += (1 if h == k else -1)*result
    return total


def check(r):
    price = 1 << 40
    w = r+2
    d = w+5
    group = price-d
    reduced = price-w
    q = 8*(1+d-w)
    pair = reduced-195
    e = [group, 1, r, 1, pair//2, pair-pair//2, 1, 1]
    require(1+d <= price//(8*50000), 'large-input scale')
    require(max(e[1:]) <= price-price//8 and min(e[H], e[K]) > d,
            'no separation of prices')
    require(pair < reduced-4*q and pair >= reduced-8*q, 'wrong success round')
    frozen = []
    for b in (0, 1):
        x = [b]*8
        x[G] = 1-b
        trace, _ = comparison(0, x)
        start = trace[:4]
        require(U <= set(start) and not J.intersection(start), 'data paid too soon')
        require(charge(start, e) == w+1, 'incorrect frozen credit')
        frozen.append(start)
    require(frozen[0] != frozen[1], 'identical paths')
    signatures, affected, covered = {}, 0, 0
    for i in range(16):
        sig = [measurement(i, b, frozen[b]) for b in (0, 1)]
        if i == 6:
            require(sig == [1, 0], 'wrong operation')
        if i == 9:
            require(sig == [0, -1], 'missed the high exterior')
        if any(sig):
            signatures[i] = sig
        for x in product((0, 1), repeat=8):
            path, val = comparison(i, x)
            require(len(path) == len(set(path)), 'duplicate data test')
            require(val == answer(i, x), 'trace error')
            require(charge(path, e)+i.bit_count() <= price, 'cost ceiling')
            if i == 6 and x[A] != x[C]:
                # The address now rules out the large input, although
                # the real path has yet to read B. All three are free.
                prior, later = path[:6], path[6:]
                require(set(prior) == {A, C, 8, 9, 10, 11}, 'wrong prefix')
                require(set(later) == J | {B}, 'third position not free')
                require(G not in path and charge(path, e) == price-195, 'unpaid call')
                affected += 1
            covered += 1
    require(set(signatures) == {6, 9} and affected == 128, 'inactive comparison')
    # A bound on the prefix by d-x alone would not be uniform in r.
    return dict(price=price, third_weight=r, initial_q=q, payment=price-195,
                coarser_allowance=1+d-2, actual_margin=196,
                valid_words=covered, mixed_real_paths=affected, signatures=signatures,
                first_prefix=frozen[0], second_prefix=frozen[1])


if __name__ == '__main__':
    print(json.dumps([check(r) for r in (1022, 65534, 1048574)], indent=2, sort_keys=True))
