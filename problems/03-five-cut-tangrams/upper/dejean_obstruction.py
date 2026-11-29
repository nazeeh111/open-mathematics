"""Exhaustive 16-letter obstruction to using a five-letter Dejean word."""
from itertools import permutations, product
from classify import display, feasible, normalize, pairings, rows


def cut_number_of_pairing(pattern):
    """Find the best common assembly order and assignment of the two copies."""
    variables = len(pattern) // 2
    assembly_edges = [set(zip(order, order[1:]))
                      for order in permutations(range(variables))]
    kept = 0
    for assignments in product(range(2), repeat=variables - 1):
        sides_to_use = list((0,) + assignments)
        sides = []
        for variable in pattern:
            sides.append(sides_to_use[variable])
            sides_to_use[variable] ^= 1
        possible_edges = [(a, b) for a, b, u, v
                          in zip(pattern, pattern[1:], sides, sides[1:]) if u == v]
        kept = max(kept, max(sum(edge in order for edge in possible_edges)
                             for order in assembly_edges))
    return len(pattern) - 1 - kept


def is_dejean_extension(word):
    """Assume the proper prefix already satisfies the distance condition."""
    n = len(word)
    for distance in range(1, n):
        size = distance // 4 + 1
        if n - distance >= size and word[n-size:n] == word[n-distance-size:n-distance]:
            return False
    return True


def forbidden_suffix(word, patterns):
    if len(word) < 10:
        return False
    tail = word[-10:]
    if sorted(tail.count(a) for a in set(tail)) != [2] * 5:
        return False
    p = normalize(tail)
    if p not in patterns:
        patterns[p] = cut_number_of_pairing(p)
    return patterns[p] <= 5


def levels(up_to):
    patterns = {}
    frontier = [()]
    yield frontier
    for _ in range(up_to):
        extensions = []
        for word in frontier:
            for letter in range(min(5, len(set(word)) + 1)):
                extend = word + (letter,)
                if is_dejean_extension(extend) and not forbidden_suffix(extend, patterns):
                    extensions.append(extend)
        frontier = extensions
        yield frontier


if __name__ == '__main__':
    for n, frontier in enumerate(levels(16)):
        print(n, len(frontier), *(display(w) for w in frontier) if n == 15 else ())
    assert not frontier

    candidates = (normalize(p) for p in pairings(5))
    cut_counts = {}
    compatible_patterns = 0
    for pattern in candidates:
        cut_number = cut_number_of_pairing(pattern)
        cut_counts[cut_number] = cut_counts.get(cut_number, 0) + 1
        if feasible(tuple(rows(pattern)), 5):
            assert cut_number == 5
            compatible_patterns += 1
    assert compatible_patterns == 57
    assert cut_counts == {1: 1, 2: 8, 3: 60, 4: 268, 5: 594, 6: 14}
    print(f'Five-pair cut counts: {sorted(cut_counts.items())}')
