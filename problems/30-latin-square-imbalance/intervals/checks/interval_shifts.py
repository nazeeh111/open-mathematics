"""Finite controls for the consecutive-shift construction."""

from cmath import exp, pi
from fractions import Fraction as F
from math import sqrt
from random import Random

from shifts import distance


def geometry(n, h, rng):
    base, start = n//32, n//8
    S = range(start, start+h)
    J = 40*h
    marked = [base+start+(3*j+1)*h-1 for j in range(4)]
    pairs = [c-s for s in S for c in marked]+list(range(base+12*h, base+48*h))
    T = set(pairs) | {n-x for x in pairs}
    assert len(T) == 2*J

    def nb(a):
        return {(x+d*s)%n for x in a for s in S for d in (-1, 1)}

    N = nb(T)
    assert not T & N and set(marked) <= N
    M = set(marked) | {n-x for x in marked}
    for i, x in enumerate(pairs):
        assert nb([x]) & M == ({marked[i%4]} if i < 4*h else set())
    for x in N:
        assert n-x in N and x != n-x and n-x not in nb([x])
    ep = []
    seen = T | N
    for stage in range(2):
        q = base+(51+6*stage)*h
        a = set(range(q, q+h))
        b = set(range(q+3*h, q+4*h))
        xx = [a, b, nb(a), nb(b)]
        for part in xx:
            assert not seen & part
            seen |= part
        ep.extend(zip(sorted(a), sorted(b)))
    assert not nb([x for e in ep for x in e]) & {x for e in ep for x in e}
    P, z = n//256, n//4
    phi = [0]*n
    for shift, val in ((0, 1), (n//2, -1)):
        for offset, size in ((z, P), (z+start, 2*P)):
            for i in range(offset+shift, offset+shift+size):
                assert not phi[i] and i not in seen
                phi[i] = val
    assert not sum(phi)
    gamma = F(len(T), n)
    amp2 = gamma**2*n/(2*P*(1+2*gamma))
    assert 0 < amp2 < 1
    for s in S:
        corr = sum(u*phi[(i+s)%n] for i, u in enumerate(phi))
        assert corr == 2*P
        z0 = (1-2*gamma)*(F(1, 3)+gamma/6)+2*gamma*(1+gamma)/4
        assert z0 - amp2*corr*(1+2*gamma)/(6*n) == F(1, 3)

    # Make ranks by sorting labels and insert the exact terminal indices.
    label = {}
    for x in N:
        if x not in label:
            label[x] = rng.random()
            label[n-x] = 1-label[x] if x in M else label[x]
    for i, (a, b) in enumerate(ep):
        delta = 1/(4 << (i//h))
        u = delta*(2*rng.randrange(round(.5/delta))+rng.random())
        label[a], label[b] = u, u+delta
    for i in range(n):
        if i not in T and i not in label:
            label[i] = (rng.random()+(rng.random() > (1+phi[i]*sqrt(amp2))/2))/2
    order = sorted(label, key=lambda x: (label[x], x))
    cut = sum(t < .5 for t in label.values())
    p = [-1]*n
    for i, x in enumerate(order):
        p[x] = i+(2*J if i >= cut else 0)
    for i, v in enumerate(pairs):
        coeff = [sum(int(label[(v+d*s)%n] < .5)-int(label[(-v+d*s)%n] < .5)
                     for d in (1, -1)) for s in S]
        want = [(-1)**i if i//4 == j else 0 for j in range(h)]
        if coeff != want:
            assert [-v0 for v0 in coeff] == want
            pairs[i] = n-v

    def use(target, perm):
        idx, used = [], set()
        for amount in target:
            x = 1 if amount != 1 else -1
            for value in (x, amount-x):
                assert value
                a, b = next((v, v-value) for v in range(J)
                            if 0 <= v-value < J and v not in used and v-value not in used)
                idx.extend((a, b))
                used.update((a, b))
        idx.extend(sorted(set(range(J))-used))
        out = perm.copy()
        for v, i in zip(pairs, idx):
            out[v] = cut+i
            out[-v] = cut+2*J-1-i
        assert sorted(out) == list(range(n))
        return out

    p = use([0]*h, p)
    old = [distance(p, s) for s in S]
    for _ in range(10):
        target = [rng.randint(-(J//3), J//3) for s in S]
        ref = use(target, p)
        y = ref.copy()
        for a, b in ep:
            if rng.randrange(2):
                y[a], y[b] = y[b], y[a]
        for s, val, orig in zip(S, target, old):
            gain = sum(abs(y[v]-y[(v+d*s)%n])-abs(p[v]-p[(v+d*s)%n])
                       for e in ep for v in e for d in (1, -1))
            assert distance(y, s) == orig+gain+2*val
    print(n, "shift interval", list(S), "terminal orbit, bias and exact changes passed",
          flush=True)


def fourier(h, rng):
    n = 2*h
    rows = [[rng.gauss(0, 1) for _ in range(n)] for _ in range(15)]

    def dft(x):
        return [sum(v*exp(-2j*pi*i*j/n) for j, v in enumerate(x))/sqrt(n)
                for i in range(n)]

    def response(x, r):
        return [sum(v*r[(i+j)%n] for j, v in enumerate(x)) for i in range(n)]

    mat = [dft(r) for r in rows]
    top = max(sum(abs(row[i])**2 for row in mat) for i in range(n))
    for t in range(13):
        y = [rng.gauss(0, 1) for _ in range(h)]+[0]*h
        norm = sqrt(sum(x*x for x in y))
        y = [v/norm for v in y]
        freq = dft(y)
        ids = sorted(range(h+1), key=lambda i: -abs(freq[i])*(1 if i in {0, h} else sqrt(2)))
        chunks = [ids[2**i-1:2**(i+1)-1] for i in range((h+1).bit_length())]
        assert sum(chunks, []) == ids
        assert sum(len(block)*max(abs(freq[i])**2 for i in block) for block in chunks) <= 3
        total = 0
        for g, row in zip(rows, mat):
            z = response(y, g)
            w = dft(z)
            assert max(abs(v-sqrt(n)*a.conjugate()*b)
                       for v, a, b in zip(w, freq, row)) < 1e-10
            total += sum(abs(v) for v in z[:h])/(len(rows)*h)
        assert total <= sqrt(2*top/len(rows))+1e-10
    print("Fourier normalization, conjugate groups and convolution bound passed at", h)


if __name__ == "__main__":
    gen = Random(9272)
    for length in (1, 2, 5, 8, 15, 32):
        fourier(length, gen)
    for length, shifts in ((16411, 1), (32768, 4), (32779, 5)):
        geometry(length, shifts, gen)
