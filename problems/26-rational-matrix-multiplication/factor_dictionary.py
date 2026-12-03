"""A rational lower bound for keeping one factor dictionary of the DPS scheme."""
from collections import Counter
from itertools import product
from pathlib import Path

from core_construct import exact_rank, SLOTS
from flips import load


def matrix_rank(vector):
    return exact_rank([vector[i:i+4] for i in range(0, 16, 4)])


def projective_signed_vectors():
    for v in product((0, 1, -1), repeat=4):
        if next((x for x in v if x), 0) == 1:
            yield v


def probe(p, q, forms):
    values = [sum(a*p[k//4]*q[k%4] for k, a in enumerate(form)) for form in forms]
    return [r for r, x in enumerate(values) if x]


def main():
    terms = load(Path(__file__).with_name('baseline48.json'))
    for axis in range(3):
        forms = [triple[axis] for triple, scale in terms]
        ranks = [matrix_rank(v) for v in forms]
        assert Counter(ranks) == {1:32, 2:16}
        assert [s+1 for s, rank in enumerate(ranks) if rank == 2] == list(SLOTS)
        counts = [0]*48
        witnesses = []
        for p,q in product(projective_signed_vectors(), repeat=2):
            support = probe(p,q,forms)
            if len(support) == 4:
                witnesses.append((p,q,[s+1 for s in support]))
                for s in support:
                    counts[s] += 1
        assert len(witnesses) == 8
        assert all(rank+count == 2 for rank,count in zip(ranks,counts))
        print('Mode',axis+1)
        for p,q,slots in witnesses:
            print(p,q,slots)
        print('Rank plus probe count equals two on all 48 factors.')


if __name__ == '__main__':
    main()
