"""Compute the Frobenius closure of the required directions for a power basis."""
from collections import Counter


def directions(n, modulus):
    q = 1 << n
    N = q-1
    powers = []
    x = 1
    for _ in range(N):
        powers.append(x)
        x <<= 1
        if x & q:
            x ^= modulus
        if x == 1:
            break
    if len(powers) != N:
        return None
    logs = {x:i for i,x in enumerate(powers)}
    terms = [i for i in range(1,n+1) if modulus & (1 << i)]
    derivative = 0
    for i in terms:
        if i % 2:
            derivative ^= powers[i-1]
    generators = [powers[(i-1-logs[derivative]) % N] for i in terms]
    basis = {}
    for v in generators:
        for _ in range(n):
            w = v
            while w and w.bit_length() in basis:
                w ^= basis[w.bit_length()]
            if w:
                basis[w.bit_length()] = w
            v = powers[2*logs[v] % N]
    return len(basis)


if __name__ == "__main__":
    for n in range(3,13):
        counts = Counter()
        for modulus in range((1 << n)+1,2 << n,2):
            rank = directions(n, modulus)
            if rank is not None:
                counts[rank] += 1
        print(n, sorted(counts.items()))
