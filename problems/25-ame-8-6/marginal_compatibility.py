"""Positive and inconsistent commuting controls for the anchored projector criterion."""
from itertools import combinations, product

Q = 7
SITES = range(8)


def mask(sites):
    return sum(1 << i for i in sites)


def plus(a, b, k):
    return tuple((x+k*y) % Q for x, y in zip(a, b))


def main():
    code = []
    for a,b,c,d in product(range(Q),repeat=4):
        word = tuple((a+b*x+c*x*x+d*x**3) % Q for x in range(Q))+(d,)
        code.append((mask(i for i,v in enumerate(word) if v),word))
    basis = [code[Q**i][1] for i in range(4)]
    assert all(sum(x*y for x,y in zip(u,v))%Q == 0 for u in basis for v in basis)
    pencils = {}
    for s in combinations(SITES,5):
        if 0 not in s:
            continue
        line = [v for w,v in code if not w & ~mask(s)]
        assert len(line) == Q
        pencils[mask(s)] = next(v for v in line if any(v))
    changed = min(pencils)
    checked = inconsistent = 0
    for u in combinations(SITES,6):
        if 0 not in u:
            continue
        plane = {v for w,v in code if not w & ~mask(u)}
        assert len(plane) == Q**2
        flags = sorted(s for s in pencils if not s & ~mask(u))
        assert len(flags) == 5
        chars = []
        for s,t in combinations(flags,2):
            x,y = pencils[s],pencils[t]
            phases = {plus(tuple(k*i%Q for i in x),y,l):
                      (k*(s==changed)+l*(t==changed))%Q
                      for k,l in product(range(Q),repeat=2)}
            assert phases.keys() == plane
            chars.append(phases)
            checked += 1
        inconsistent += any(f!=chars[0] for f in chars)
    assert (len(pencils),checked,inconsistent)==(35,210,3)
    print("35 anchored projectors, 210 products span the required plane; "
          "one changed character breaks exactly three six-site tests")


if __name__ == "__main__":
    main()
