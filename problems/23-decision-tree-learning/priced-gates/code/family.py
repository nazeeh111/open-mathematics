"""Check the smallest cyclic child in the example and a short hidden composition."""
from itertools import combinations
import json

from budget import bits, demand
from hidden import audit
from sandwich import hierarchy, lists


def subsets(mask, size):
    for group in combinations(bits(mask), size):
        yield sum(group)


def cycle(u=4):
    m = 3*u
    full = (1 << m)-1
    ban = {sum(1 << ((i+j) % m) for j in range(u)) for i in range(m)}
    def f(x):
        return int(x.bit_count() > u or (x.bit_count() == u and x not in ban))
    pos = set(subsets(full, u)) - ban
    negative = set()
    accepted = 0
    for x in range(1 << m):
        b = f(x)
        demand(b == any(t & x == t for t in pos), "bad cyclic supports")
        accepted += b
        if not b and all(f(x | i) for i in bits(full ^ x)):
            negative.add(full ^ x)
    blocked = 0
    for i in bits(full):
        for j in bits(full ^ i):
            demand(any(x & j and not x & i and not f((x ^ j) | i) for x in pos),
                   "comparable cyclic variables")
            blocked += 1
    pair = lists((negative, pos))
    tree = hierarchy(pair, full)
    demand(len(tree) == 1+m and not tree[full][1], "cyclic modules")
    return dict(n=m, positive=len(pos), negative=len(negative), accepted=accepted,
                absent_comparisons=blocked, shortest=min(p.bit_count() for r in pair for p in r))


def selector(u, w):
    control = (1 << (2*u))-1
    addresses = tuple(subsets(control, u))
    special = addresses[-1]
    ordinary = {x: 1 << (2*u+i) for i, x in enumerate(addresses[:-1])}
    data = tuple(ordinary.values())
    demand(1 < w and w*w <= len(data), "special address")
    groups = tuple(sum(data[w*i:w*(i+1)]) for i in range(w))
    def value(x):
        c = x & control
        if c == special:
            return int(any(x & group == group for group in groups))
        if c in ordinary:
            return int(bool(x & ordinary[c]))
        return int(c.bit_count() > u)
    return control, ordinary, special, groups, value


def outer(u=4, w=2):
    control, ordinary, special, groups, value = selector(u, w)
    full = control | sum(ordinary.values())
    pos, neg = (set(subsets(control, u+1)) for _ in range(2))
    for addr, i in ordinary.items():
        pos.add(addr | i)
        neg.add((control ^ addr) | i)
    pos.update(special | g for g in groups)
    choices = [0]
    for g in groups:
        choices = [k | i for k in choices for i in bits(g)]
    neg.update((control ^ special) | z for z in choices)
    pair = lists((neg, pos))
    for b, rows in enumerate(pair):
        for p in rows:
            z = p if b else p ^ full
            demand(value(z) == b and all(value(z ^ i) != b for i in bits(p)), "bad prime")
    # A permutation is ruled out by its action on this explicit family.
    failed = 0
    for i, j in combinations(bits(full), 2):
        demand(any((p ^ i ^ j) not in pos for p in pos if bool(p & i) != bool(p & j)),
               "exchangeable gate inputs")
        failed += 1
    return dict(arity=full.bit_count(), positive=len(pos), negative=len(neg),
                non_swaps=failed, controls=control.bit_count(), data=len(ordinary),
                special_witnesses=groups, special=special)


def small():
    # This instance uses four control literals and five three-bit
    # majorities. The exceptional OR uses four of those five groups.
    control, ordinary, _, _, q = selector(2, 2)
    def oracle(x):
        z = x & control
        for j, mask in enumerate(ordinary.values()):
            if ((x >> (4+3*j)) & 7).bit_count() >= 2:
                z |= mask
        return q(z)
    # The exceptional OR of two pairs costs 9+12*9 positive leaves
    # and 12*12 negative ones. Ordinary middle addresses cost six each.
    n, s = 4+3*len(ordinary), 8+6*len(ordinary)+9+12*9+12*12
    result = audit(n, s, oracle, False)
    demand(result["log"]["max_arity"] == 9, "lost logical position")
    return result


def double_address():
    """Two exceptional addresses see different thresholds of the same bits.

    Keep one further address for the OR of disjoint ANDs. Work at the
    *logical* root here. Test each prime with deletions and each swap by
    action on the entire positive family.
    """
    u = 4
    controls = (1 << (2*u))-1
    addr = tuple(subsets(controls, u))
    x, y, z = addr[-3:]
    data = {a: 1 << (2*u+i) for i, a in enumerate(addr[:-3])}
    values = tuple(data.values())
    terms = (sum(values[:2]), sum(values[2:4]))
    shared = ((1 << (1 << u))-1) << (2*u+len(data))
    full = controls | sum(values) | shared

    def oracle(point):
        a = point & controls
        if a == x:
            return int(any(point & h == h for h in terms))
        if a == y or a == z:
            return int((point & shared).bit_count() >= (1 if a == y else 2))
        if a in data:
            return int(bool(point & data[a]))
        return int(a.bit_count() > u)

    pos = set(subsets(controls, u+1))
    neg = set(pos)
    for a, i in data.items():
        pos.add(a | i)
        neg.add((controls ^ a) | i)
    pos.update(x | h for h in terms)
    neg.update((controls ^ x) | i | j for i in bits(terms[0]) for j in bits(terms[1]))
    pos.update(y | i for i in bits(shared))
    neg.add((controls ^ y) | shared)
    pos.update(z | ij for ij in subsets(shared, 2))
    neg.update((controls ^ z) | (shared ^ i) for i in bits(shared))
    for b, side in enumerate((neg, pos)):
        for row in side:
            a = row if b else full ^ row
            demand(oracle(a) == b and all(oracle(a ^ i) != b for i in bits(row)), "prime test")
    exchangeable = 0
    compared = 0
    for i, j in combinations(bits(full), 2):
        stable = all((p ^ i ^ j) in pos for p in pos if bool(p & i) != bool(p & j))
        demand(stable == bool(i & shared and j & shared), "unexpected swap")
        exchangeable += stable
        compared += 1
    # Materialize the logical class budget at u=4 with the lower bound
    # p >= u on each substituted class, ignoring any further reductions.
    from math import comb
    expensive, free = len(values)-4, 2*u+5
    bound = (1 << free)*sum(comb(expensive, j) for j in range(1+min(expensive, 7*(5*u-1)//u)))
    return dict(controls=2*u, full_arity=full.bit_count(), data=len(data),
                shared=shared.bit_count(), positive=len(pos), negative=len(neg),
                compared=compared, interchangeable=exchangeable,
                free=free, expensive=expensive, upper_supports=bound)


def shared_oracle():
    # Scaled instance with two threshold addresses, four majority data
    # blocks and no exceptional OR. Supply just the raw membership callback.
    addr = tuple(subsets(15, 2))
    groups = dict(zip(addr[:4], (7 << (4+3*i) for i in range(4))))
    def oracle(x):
        c = x & 15
        if c in groups:
            return int((x & groups[c]).bit_count() >= 2)
        if c in addr[4:]:
            return int((x >> 16).bit_count() >= (1 if c == addr[4] else 2))
        return int(c.bit_count() > 2)
    result = audit(20, 8+4*6+5+10, oracle, False)
    demand(result["log"]["max_arity"] == 12 and result["log"]["merged_slots"] >= 3,
           "missed shared threshold class")
    return result


if __name__ == "__main__":
    print(json.dumps(dict(cyclic=cycle(), gate=outer(), learning=small(),
                          combined=double_address(), shared=shared_oracle()),
                     sort_keys=True, indent=2))
