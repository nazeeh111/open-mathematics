"""Check the overlapping-triples example at exact leaf corners and with memberships."""
from argparse import ArgumentParser
from fractions import Fraction
from json import dumps
from math import comb

from rank_lifts import learn
from trees import bits, demand, leaves, summary, unfold


def run(k, identify):
    controls = (1 << (2*k))-1
    words = [x for x in range(controls+1) if x.bit_count() == k]
    M = len(words)
    n = M+2*k
    full = (1 << n)-1
    slots = {z: tuple(1 << (2*k+(j+t) % M) for t in range(3)) for j, z in enumerate(words)}

    def oracle(x):
        address = x & controls
        if address in slots:
            return int((x & sum(slots[address])).bit_count() >= 2)
        return int(address.bit_count() > k)

    def step(state):
        seen, positive = state
        if (seen & controls) != controls:
            for y in (positive, seen ^ positive):
                if y.bit_count() > k:
                    return int(y == positive)
            i = (controls ^ seen) & -(controls ^ seen)
        else:
            address = positive & controls
            if address not in slots:
                return int(address.bit_count() > k)
            if (positive & ~controls).bit_count() >= 2:
                return 1
            if ((seen ^ positive) & ~controls).bit_count() >= 2:
                return 0
            i = next(x for x in slots[address] if not x & seen)
        return i, (seen | i, positive), (seen | i, positive | i)

    t = unfold((0, 0), step)
    H = 2*comb(2*k, k+1)+6*M
    demand(summary(t) == (H, 2*k+3), 'extremal leaf count')
    for seen, ones, b in leaves(t):
        p = ones if b else seen ^ ones
        extreme = p if b else full ^ p
        demand(oracle(extreme) == b and all(oracle(extreme ^ i) != b for i in bits(p)),
               'nonminimal support')
    indices = [sum(1 << x for x, a in enumerate(words) if (1 << (j+2*k)) in slots[a])
               for j in range(M)]
    demand(all(m.bit_count() == 3 for m in indices) and len(set(indices)) == M,
           'two positions not distinguished')
    r = {}
    if identify:
        u = learn(n, H, Fraction(1, 4), oracle, stats=r)
        demand(u is not None and summary(u)[0] <= H, 'failed comparison tree')
        wrong = 0
        for seen, ones, b in leaves(u):
            if oracle(ones) == b == oracle(ones | (full ^ seen)):
                continue
            demand(n <= 16, 'large unexpected impure leaf')
            free = full ^ seen
            wrong += sum(oracle(ones | z) != b for z in range(1 << n) if not z & ~free)
        demand(4*wrong <= 1 << n, 'too much error')
        r['wrong'] = wrong
    print(dumps(dict(k=k, addresses=M, n=n, H=H, packing=M//3, learned=r),
                sort_keys=True), flush=True)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--learn', type=int)
    opt = parser.parse_args()
    if opt.learn is not None:
        demand(opt.learn >= 2, 'need six or more addresses')
        run(opt.learn, True)
    else:
        for i in (2, 3, 4, 5):
            run(i, i == 2)
