"""Finite checks for the long-word argument of the conditional counting theorem.

The hidden chain selects one of 32 markers and an ordering of three bits.
An outside bit is constrained by the first marker. After two informative
names a constant table fills out 128 stages without changing the event.
All probabilities are exact Fractions. Only log evaluations use floats.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import permutations
from math import fsum, isqrt, log2


def normalized(counts):
    total = sum(counts.values())
    return {x: w/total for x, w in counts.items()}


def divergence(p, q):
    return fsum(float(a)*log2(a/q[x]) for x, a in p.items())


def law():
    weights = {}
    for outside in (0, 1):
        for i in range(32):
            for data in range(8):
                weights[(1 << (3+i)) | data, outside] = Q(1 << (6*data.bit_count()))
        weights[0, outside] = Q(1)
    return normalized(weights)


def experiment(mu, i, order):
    s = (1 << (3+i)) | 7
    names, sets, events = [], [], []
    for a, bit in enumerate(order[:2]):
        s ^= bit
        sets.append(s)
        names.append(s)
        e = {x: w for x, w in mu.items()
             if not (x[0] & ~s) and (a == 0 or x[1] == i % 2)}
        assert sum(e.values()) >= Q(1, 1 << 40)
        assert sum(w for x, w in e.items() if x[0] == s)*2 >= sum(e.values())
        events.append(e)
    # Ensure this test really has an additional prefix constraint.
    assert len(events[1]) == len(events[0])//4+1
    return tuple(names), tuple(sets), tuple(events)


def coupled(events, ref):
    """Exact transition enumeration, including the indicator of a redraw."""
    observed = {(z,): w for z, w in normalized(events[0]).items()}
    changes = Q()
    for old, new in zip(events, events[1:]):
        nxt = {}
        cost = Q()
        for path, w in observed.items():
            if path[-1] in new:
                nxt[path+(path[-1],)] = w
            else:
                cost += w
                for z, q in normalized(new).items():
                    nxt[path+(z,)] = w*q
        assert cost == 1-sum(new.values())/sum(old.values())
        changes += cost
        observed = nxt
    for h, event in enumerate(events):
        marginal = defaultdict(Q)
        for path, w in observed.items():
            marginal[path[h]] += w
        assert marginal == normalized(event)
    reference = {}
    for path in observed:
        w = ref[path[0]]
        for x, y in zip(path, path[1:]):
            w *= (ref[y]+int(x == y))/2
        reference[path] = w
    return observed, reference, changes


def verify(record):
    mu = law()
    groups = defaultdict(list)
    # k=40, ell=1. For b=4096 no record is used. For b=320 the
    # bin width is exactly 4. Unused controls are identically zero.
    for i in range(32):
        for order in permutations((1, 2, 4)):
            names, sets, events = experiment(mu, i, order)
            start = [0]
            if record:
                bins = [int(-log2(sum(e.values()))//4) for e in events]
                for r, e in zip(bins, events):
                    assert sum(e.values())*(1 << (4*r)) <= 1
                    assert sum(e.values())*(1 << (4*r+4)) > 1
                if bins[0] != bins[1]:
                    start.append(1)
            rec = tuple((h, sets[h]) for h in start) if record else ()
            for first, stop in zip(start, start[1:]+[2]):
                key = rec, names[:first], stop
                ref = normalized(events[first]) if record else mu
                obs, proposal, changes = coupled(events[first:stop], ref)
                groups[key].append((names[first:stop], ref, obs, proposal, changes))
    calls = 0
    for (rec, prefix, stop), rows in groups.items():
        ref = rows[0][1]
        mix = defaultdict(Q)
        multiplicity = defaultdict(int)
        n = len(rows)
        for names, candidate, obs, proposal, changes in rows:
            assert candidate == ref
            multiplicity[names] += 1
            for path, p in obs.items():
                mix[path] += p/n
                calls += 1
        # Check both the unpadded informative segment and the actual long
        # group. The deterministic repetitions have no entropy. The sample
        # stays fixed and their reference probabilities multiply.
        for extra in ([0, 126] if stop == 2 else [0]):
            d = stop-len(prefix)+extra
            H = fsum((r/n)*log2(n/r) for r in multiplicity.values())
            I = fsum(divergence(obs, mix) for _, _, obs, _, _ in rows)/n
            kl = 0.0
            num = Q()
            for names, _, obs, proposal, changes in rows:
                kl += divergence(obs, proposal)/n
                kl += extra*fsum(float(p)*log2(2/(1+ref[path[-1]]))
                                 for path, p in obs.items())/n
                num += changes/n
            assert 0.5*H <= I+d+1e-10
            assert I <= kl+1e-10
            assert kl <= (0 if record else 40)+d+(5 if record else 41)*num+1e-10
            if not record and not extra:
                assert 0.5*H > d
                print(f'H={H:.6f}, I={I:.6f}, expected redraws={float(num):.6f}, '
                      f'mean reference divergence={kl:.6f}')
    print(f'record={record}, {len(groups)} conditional groups, '
          f'{calls} coupled trajectories')


def verify_lower():
    # Check the numerical choices in both branches of the lower bound.
    # All comparisons here use integer or rational arithmetic. The lag
    # check upper bounds Euler's number by 3 and rounds the logarithm up.
    short, cyclic, weak = 0, 0, 0
    for ell in (1, 2, 5, 9, 12):
        alpha = Q(1, 1 << ell)
        for k in (128*ell, 4096, 1 << 18, 1 << 22, 1 << 28):
            for b in (k//2, k, k+1, 2*k+9, 256*k+7, k*k):
                K = min(k, b)
                if K < 128*ell:
                    continue
                for t in (1, 2, 4, k//4, k, 2*k+1, k*k, (1 << 18)-1,
                          1 << 18, (1 << 18)+1, (1 << 22)+7):
                    T = min(t, b//4, K//(32*alpha))
                    ratio = Q(K*T, b)
                    lam = Q(K, 8*T)
                    if ratio <= 1 << 18:
                        m, R = T, 1
                        g = min(K//8, b//(2*T))
                        assert 16*T*g >= min(K*T, b)
                        short += 1
                    else:
                        R = isqrt(K*T//b)
                        m, g = T//R, b//(2*T)
                        assert R >= 512
                        assert lam*m >= 2*g*(3*(R+1)-1).bit_length()
                        assert 8*m*g*(R+1) >= b
                        cyclic += 1
                    r = g*(R+1)
                    assert 1 <= m*R <= T and m*r <= b and 4*r <= K
                    assert r + T.bit_length() + lam*(T+1) <= K
                    assert lam >= 4*alpha
                    weak += lam < 1
    assert short and cyclic and weak
    print(f'{short} single-round and {cyclic} cyclic parameter choices, '
          f'{weak} with exponent spacing below one')


if __name__ == '__main__':
    verify(False)
    verify(True)
    verify_lower()
