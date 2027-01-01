"""Exact, exhaustive checks of the cyclic distribution and its transcripts."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial


def split(bits, g):
    if not bits:
        yield ()
        return
    for part in combinations(bits, g):
        for rest in split(tuple(i for i in bits if i not in part), g):
            yield (sum(part),) + rest


def verify(r, g, m):
    b, t = r*m, m*(r//g-1)
    assert r % g == 0 and r**g <= 2**m
    blocks = [tuple(1 << (a*r+i) for i in range(r)) for a in range(m)]
    # Scale all masses so the empty atom has integer mass one.
    atoms = {0: (t+1, 1)}
    for h in range(1, t+1):
        turn, a = divmod(h-1, m)
        for xs in combinations(blocks[a], r-(turn+1)*g):
            x = sum(xs)
            assert x not in atoms
            atoms[x] = (h, 4**(t+1-h))
    Z = sum(w for _, w in atoms.values())
    D = b + 2*(t+1)
    assert Z <= 2**D
    words = set()
    reads, minimum = 0, Q(1)
    for parts in product(*(split(block, g) for block in blocks)):
        free = (1 << b)-1-sum(s[0] for s in parts)
        word = []
        for h in range(1, t+1):
            turn, a = divmod(h-1, m)
            admissible = [(x, i, w) for x, (i, w) in atoms.items()
                          if x & ~free == 0]
            current = [(x, w) for x, i, w in admissible if i == h]
            assert all(i >= h for x, i, w in admissible)
            assert len(current) == 1
            x, weight = current[0]
            assert x == free & sum(blocks[a])
            for d in range(1, t+2-h):
                count = sum(i == h+d for x, i, w in admissible)
                assert count <= 2**d
            conditional = Q(weight, sum(w for x, i, w in admissible))
            assert conditional >= Q(1, 2)
            minimum = min(minimum, conditional)
            word.append(x)
            assert not parts[a][turn+1] & ~free
            free -= parts[a][turn+1]
            reads += 1
        assert not free
        assert tuple(word) not in words
        words.add(tuple(word))
        for a in range(m):
            remainders = [sum(blocks[a]), *word[a::m], 0]
            assert tuple(x ^ y for x, y in zip(remainders, remainders[1:])) == parts[a]
    assert len(words) == (factorial(r)//factorial(g)**(r//g))**m
    print(f'r={r}, g={g}, m={m}, {len(words)} words, {reads} reads, '
          f'minimum success {minimum}')


if __name__ == '__main__':
    for args in [(2, 1, 1), (4, 1, 2), (4, 2, 4)]:
        verify(*args)
