"""A complete order-eight Latin profile outside the canonical boundary domination."""
from itertools import permutations


def profile():
    rounds = [tuple([(i + t) % 3 for i in range(3)]
                    + [3 + (i + t) % 5 for i in range(5)]) for t in range(3)]
    while len(rounds) < 8:
        rounds.append(next(p for p in permutations(range(8))
                           if all(p[i] != row[i] for row in rounds for i in range(8))))
    return rounds


def main():
    rounds = profile()
    assert all(len({p[i] for p in rounds}) == 8 for i in range(8))
    count = 0
    for p in permutations(range(8)):
        rank = [next(t for t, row in enumerate(rounds) if row[i] == p[i])
                for i in range(8)]
        if not any(rank[i] > t > rank[p.index(w)]
                   for t, row in enumerate(rounds) for i, w in enumerate(row)):
            count += 1
    print('rounds', *rounds, sep='\n')
    print('stable matchings', count)


if __name__ == '__main__':
    main()
