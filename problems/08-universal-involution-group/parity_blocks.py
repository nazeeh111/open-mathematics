"""Check the finite rank-three coverage used in the ordinary finiteness proof."""
from collections import Counter
from itertools import permutations

from first_residual_module import Group


def main():
    group = Group()
    mul = group.multiply
    parity = [sum(1 << j for j in range(3) if word.count(j) % 2) for word in group.words]
    assert len(parity) == 2048 and Counter(parity) == {j: 256 for j in range(8)}
    for j, row in enumerate(group.right_marks):
        assert all(parity[row[h]] == parity[h] ^ (1 << j) for h in range(2048))

    # Independently test square-one status rather than selecting by parity.
    invs = [h for h in range(2048) if mul(h, h) == 0]
    colors = {c: [h for h in invs if parity[h] == c] for c in (1, 2, 4)}
    assert all(len(xs) == 64 for xs in colors.values())
    required = {h for h in range(2048) if parity[h] not in (0, 7)}
    known = required.intersection(invs)
    counts = [len(known)]
    for i, j in permutations(colors, 2):
        for p in colors[i]:
            for v in colors[j]:
                known.add(mul(p, v))
    counts.append(len(known) - sum(counts))

    # For each u retain one explicit decomposition u=[p,q] with the given
    # color of p. The proof only needs p and v to have distinct colors.
    for i in colors:
        choices = {}
        for p in colors[i]:
            for j in colors:
                if j == i:
                    continue
                for q in colors[j]:
                    pq = mul(p, q)
                    choices.setdefault(mul(pq, pq), (p, q))
        for u, (p, q) in choices.items():
            assert mul(q, mul(p, q)) == mul(p, u)
            for k in colors:
                if k != i:
                    known.update(mul(u, v) for v in colors[k])
    counts.append(len(known) - sum(counts))
    assert known == required and counts == [192, 768, 576]
    print('Covered all 1536 elements of parity weight 1 or 2.')
    print('New elements from involutions, products and commutator products:', *counts)


if __name__ == '__main__':
    main()
