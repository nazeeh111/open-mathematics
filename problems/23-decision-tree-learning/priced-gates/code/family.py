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


if __name__ == "__main__":
    print(json.dumps(dict(cyclic=cycle(), gate=outer(), learning=small()),
                     sort_keys=True, indent=2))
