"""Construct a span-first word by disjoint swaps of pairs of window labels."""
from random import Random


def span(gens):
    values = {0}
    for v in gens:
        values.update({x ^ v for x in values})
    return values


def main():
    n = 11
    q = 1 << n
    N = q-1
    powers = []
    x = 1
    for _ in range(N):
        powers.append(x)
        x <<= 1
        if x & q:
            x ^= 2053
    assert x == 1 and len(set(powers)) == N
    logs = {x:i for i,x in enumerate(powers)}

    def mul(x,y):
        return powers[(logs[x]+logs[y]) % N] if x and y else 0

    def trace(x):
        value = 0
        for _ in range(n):
            value ^= x
            x = mul(x,x)
        assert value in (0,1)
        return value

    traces = [trace(x) for x in range(q)]
    labels = [sum(traces[mul(powers[j], x)] << j for j in range(n)) for x in range(q)]
    assert len(set(labels)) == q
    directions = sorted({mul(powers[j], labels.index(1 << j)) for j in range(n)})
    required = span(directions)
    rng = Random(7)
    for attempt in range(1,20001):
        H = span(directions + [rng.randrange(1,q) for _ in range(3)])
        if len(H) != 32:
            continue
        # E and alpha^k E are disjoint iff (1+alpha^k)a lies outside H+alpha^k H.
        blocked = set(H)
        for k in range(1,n):
            z = powers[k]
            scaled = {mul(z,h) for h in H}
            inv = powers[-logs[1 ^ z] % N]
            blocked.update(mul(inv,h ^ v) for h in H for v in scaled)
            if len(blocked) == q:
                break
        if len(blocked) < q:
            a = min(set(range(q))-blocked)
            E = {a ^ h for h in H}
            break
    else:
        raise ValueError("No disjoint flat found")
    ones = [traces[x] ^ (x in E) for x in powers]
    windows = [sum(ones[(i+j)%N] << j for j in range(n)) for i in range(N)]
    assert set(windows) == set(range(1,q))
    successors = dict(zip(windows, ones[n:] + ones[:n]))
    taps = sum(successors[1 << j] << j for j in range(n))
    mismatches = sum(((u & taps).bit_count()%2) != b for u,b in successors.items())
    for k in range(1,N):
        corr = sum(1 if b == ones[(i+k)%N] else -1 for i,b in enumerate(ones))
        if corr != -1:
            break
    assert corr != -1 and mismatches
    print("polynomial=2053 order=11, required translation directions:", directions)
    print("attempt", attempt, "offset", a, "H", sorted(H))
    print("changed bits",len(E),"distinct nonzero windows",len(set(windows)),
          "unit-state rule mismatches",mismatches,"first failed lag",k,"correlation",corr)


if __name__ == "__main__":
    main()
