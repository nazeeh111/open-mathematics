"""Replay the successful order-82 annealing restart, from before its shuffle.

The finite proof needs only the integer data and the verifier in attainment.py.
This script records the search separately. It uses floating point for acceptance.
"""
from math import exp
from attainment import audit, lean_inputs

MOD = 82
LOW = 2268
MASK64 = (1 << 64)-1


class Generator:
    """xorshift64* with the high 32 output bits."""

    def __init__(self, state):
        self.state = state

    def draw(self):
        x = self.state
        x ^= x >> 12
        x ^= (x << 25) & MASK64
        x ^= x >> 27
        self.state = x
        return (x * 2685821657736338717 & MASK64) >> 32

    def below(self, n):
        return self.draw()*n >> 32


def turn(x):
    return (9*x+41) % MOD


def orbit(t):
    return min(t % MOD, -t % MOD, 9*t % MOD, -9*t % MOD)


NAMES = sorted({orbit(t) for t in range(1, MOD)})
COLOR = [NAMES.index(orbit(t)) if t else -1 for t in range(MOD)]
assert len(NAMES) == 21 and NAMES[-1] == 41


def weights(u):
    # An edge of the lower half contributes the weight of its later endpoint.
    sums = [0]*21
    for j, y in enumerate(u):
        for x in u[:j]:
            sums[COLOR[y-x]] += 81-2*j
    return sums


def energy(sums):
    # The 20 ordinary orbits should have (d-2268)/2 in {0,1}.
    # The single antipodal shift is targeted at 2266 before repair.
    total = (274-sums[-1])**2
    for v in sums[:-1]:
        assert v % 2 == 0
        x = (2*41**2-LOW-v)//2
        total += x*(x-1)
    return total


def proposal(u, sums, i, j):
    # Only edges at the two transposed ranks can change their weight.
    new = sums.copy()
    for k in range(j):
        if k != i:
            change = 2*(j-max(i,k))
            new[COLOR[u[i]-u[k]]] -= change
            new[COLOR[u[j]-u[k]]] += change
    return new


def repaired(u):
    p = [None]*MOD
    for i,x in enumerate(u):
        p[x],p[turn(x)] = i,81-i
    p[u[1]],p[u[2]],p[u[0]] = 0,1,2
    return p


def replay():
    # These two integers record the chosen support and the generator state
    # just before restart 5479 of the search with initial seed 540031.
    mask = 162041052700
    rng = Generator(1983474103536710485)
    u = [0] + [x for j in range(1,41) if mask >> j & 1 for x in (j, MOD-j)]
    assert sorted(u+[turn(x) for x in u]) == list(range(MOD))
    for i in range(40,0,-1):
        j = rng.below(i+1)
        u[i],u[j] = u[j],u[i]
    for i,x in enumerate([4,45]):
        j = u.index(x)
        u[i],u[j] = u[j],u[i]
    assert rng.state == 16891589564703556432
    best = u.copy()
    record = energy(weights(u))
    for run, temp in enumerate([170,6,6,17]):
        if run and record > 23:
            break
        u = best.copy()
        sums = weights(u)
        score = energy(sums)
        for phase in range(96):
            heat = temp*(0.38/temp)**(phase/95)
            for _ in range(102 if run else 375):
                i = 2+rng.below(38)
                j = i+1
                if rng.draw() & 15 == 0 and j < 40:
                    j += rng.below(min(6,41-j))
                new = proposal(u,sums,i,j)
                value = energy(new)
                if value > score and (value-score > 19*heat or
                        rng.draw() >= (1 << 32)*exp((score-value)/heat)):
                    continue
                u[i],u[j] = u[j],u[i]
                sums,score = new,value
                if score < record:
                    best,record = u.copy(),score
                    assert sums == weights(u)
                if score == 0:
                    p = repaired(u)
                    if all(sum(abs(p[x]-p[(x+t) % MOD]) for x in range(MOD))
                           in (LOW, LOW+2) for t in range(1,42)):
                        return u, p
    raise RuntimeError(f"Restart did not reproduce the hit. Lowest energy was {record}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization so that checks are active.")
    u,p = replay()
    assert p == lean_inputs()[82]
    _, value = audit(p)
    print("Lower arguments before the repair", *u)
    print("Reproduced the order-82 certificate with imbalance", value)
