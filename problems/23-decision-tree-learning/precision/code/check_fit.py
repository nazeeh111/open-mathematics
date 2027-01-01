"""Cross-check a small increasing instance against the project's real fitter.

This miniature keeps the layer and tie rules. It omits Z and the majority
and uses only three controls. The independent search enumerates all legal
faces by bitsets of input words. The project run receives only the oracle,
the exact minimum size, and numerical parameters.
"""
from fractions import Fraction as Q
from functools import cache
import phase_fit


# Three controls, G1, G2, G3, Y11, Y21, Y22, Y31.
N = 10
BITS = tuple(1 << i for i in range(N))
G1, G2, G3, Y11, Y21, Y22, Y31 = BITS[3:]


def oracle(word):
    x = 7 & ~word
    if x == 0 and (word & G1 and word & Y11 or word & G3 and word & Y31):
        return 1
    return int(bool(word & G2 and (x == 0 or x == 1 and word & Y21
                                   or x == 2 and word & Y22)))


ALL = (1 << (1 << N))-1
TRUE = sum(1 << w for w in range(1 << N) if oracle(w))
HIGH = {i: sum(1 << w for w in range(1 << N) if w & i) for i in BITS}
PIVOT = {i: sum(1 << w for w in range(1 << N)
                if oracle(w) != oracle(w ^ i)) for i in BITS}


@cache
def minimum(face):
    if face & TRUE in (0, face):
        return 1
    return min(minimum(face & up) + minimum(face & ~up)
               for up in HIGH.values() if face & up not in (0, face))


def enumerate_search(s, u, t):
    L = (2*s-1).bit_length()
    depth = L+u+12
    alpha, beta = Q(1, 2**(u+5)), Q(1, 2**t)
    c0, theta = beta/(256*s), beta/(32*depth)

    def mass(face):
        pos = (face & TRUE).bit_count()
        total = face.bit_count()
        return min(pos, total-pos) + alpha*total

    bound = c0*mass(ALL)
    todo = [ALL]
    states = {ALL}
    active = {}
    for face in todo:
        if face.bit_count().bit_length() <= N-depth:
            continue
        score = mass(face)
        if score < bound:
            continue
        for i, high in HIGH.items():
            up = face & high
            if up in (0, face):
                continue
            if (face & PIVOT[i]).bit_count() < theta*score:
                continue
            active.setdefault(face, set()).add(i)
            for child in (up, face ^ up):
                if child not in states:
                    states.add(child)
                    todo.append(child)
    # Both histories fix exactly the same controls with different data names.
    before_last = set()
    for first, last, winner in ((1, 2, Y22), (2, 1, Y21)):
        face = ALL
        for bit in (Y11, first, G1, winner, 4, G2, Y31, last, G3):
            assert bit in active[face]
            if bit == G3:
                before_last.add(face)
            face &= ~HIGH[bit] if bit in (G1, G2, G3) else HIGH[bit]
            assert face in states
    assert len(before_last) == 2
    return len(states), len(active), depth, alpha, c0, theta


if __name__ == '__main__':
    assert all(oracle(w) <= oracle(w | i)
               for w in range(1 << N) for i in BITS)
    s = minimum(ALL)
    for u, t in [(3, 1), (3, 3), (16, 1), (16, 16)]:
        states, active, h, alpha, c0, theta = enumerate_search(s, u, t)
        run = phase_fit.learn(N, s, Q(2, 2**u), oracle, t=t)
        plan = run.plan
        assert not plan.experimental and not run.capped
        assert (plan.depth, plan.floor) == (h, alpha)
        assert (plan.mass, plan.influence) == (c0/2, theta/2)
        assert run.states[0] == states
        assert run.leaves == s
        assert all(phase_fit.predict(run.tree, w) == oracle(w) for w in range(1 << N))
        print(f'u={u}, t={t}, {s} leaves, {states} states, {active} active, '
              f'{run.query_count} membership calls, two distinct final active faces')
