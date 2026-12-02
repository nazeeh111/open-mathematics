"""Test disjoint palettes on the spokes and two cycles of the Petersen graph."""
from itertools import product
from pilot import direct_accepts

outer = tuple((i, (i + 1) % 5) for i in range(5))
# Column i misses both ends of outer i.
inner = tuple(((i + 2) % 5, (i + 4) % 5) for i in range(5))
edges = outer + tuple((u + 5, v + 5) for u, v in inner)
edges += tuple((i, i + 5) for i in range(5))


def cycle_words(cycle):
    for word in product(range(4), repeat=5):
        if len(set(word)) != 4 or not direct_accepts(cycle, word):
            continue
        yield word


def compatible(marks, row, col):
    shared = set(row).intersection(col)
    if not shared:
        return True
    s, = shared
    u, = set(row) - shared
    v, = set(col) - shared
    return marks[s] != marks[u] and marks[s] != marks[v]


def check():
    outer_words = [w for w in cycle_words(outer)
                   if list(dict.fromkeys(w)) == [0, 1, 2, 3]]
    inner_words = list(cycle_words(inner))
    assert len(outer_words) == 5 and len(inner_words) == 120
    for minority in ((), (0,), (0, 1), (0, 2)):
        marks = [i in minority for i in range(5)]
        forbidden = [(i, j) for i, a in enumerate(outer) for j, b in enumerate(inner)
                     if not compatible(marks, a, b)]
        count = sum(all(a[i] != b[j] for i, j in forbidden)
                    for a in outer_words for b in inner_words)
        assert count == 0
        print('minority', minority, 'valid pairs', count, 'of', len(outer_words)*len(inner_words))
    witness = tuple(range(5)) * 2 + (5,) * 5
    assert direct_accepts(edges, witness)
    print('Verified 1+5 witness on the Petersen graph.')
    complete = tuple((i, 3+j) for i in range(3) for j in range(3))
    for k, word in [(2, (0, 2, 3, 2, 1, 4, 3, 5, 1)),
                    (3, (0, 3, 4, 3, 1, 5, 4, 5, 2))]:
        assert all((word[3*i+j] < k) == (i == j)
                   for i in range(3) for j in range(3))
        assert direct_accepts(complete, word)
        print(f'Verified {k}+{6-k} witness on K3,3.')


def check_join():
    joined = ((0,5),(5,7),(1,2),(1,6),(6,8),(2,3),(2,7),(7,9),
              (3,4),(3,8),(8,5),(4,0),(4,9),(9,6),(10,14),(10,15),
              (11,13),(11,14),(11,15),(12,13),(12,14),(12,15),(0,13),(10,1))
    matching = {0, 2, 4, 7, 8, 14, 16, 21}
    assert sorted(v for e in matching for v in joined[e]) == list(range(16))
    for k, word in [
        (1, (0,1,0,1,0,2,3,0,0,3,4,5,4,2,0,1,0,2,5,4,3,0,3,4)),
        (2, (0,2,0,2,0,3,4,0,1,4,5,3,5,3,0,3,0,2,5,5,3,1,4,5)),
    ]:
        assert all((c < k) == (e in matching) for e, c in enumerate(word))
        assert direct_accepts(joined, word)
        print(f'Verified {k}+{6-k} witness on the connected two-edge sum.')


if __name__ == '__main__':
    check()
    check_join()
