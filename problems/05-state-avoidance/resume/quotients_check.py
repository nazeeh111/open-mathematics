"""Replay the primitive example and check the pair and merge criteria."""

from collections import deque
from itertools import combinations, product


def preimage(letter, target):
    return frozenset(x for x, y in enumerate(letter) if y == target)


def distances(letters, initial):
    """Breadth-first search on full subset images."""
    result = {initial: 0}
    queue = deque([initial])
    while queue:
        current = queue.popleft()
        for letter in letters:
            image = frozenset(letter[x] for x in current)
            if image not in result:
                result[image] = result[current] + 1
                queue.append(image)
    return result


def avoidance(letters, initial, target):
    reached = distances(letters, initial)
    return min((depth for image, depth in reached.items() if target not in image),
               default=float("inf"))


def pair_formula(letters, target):
    """Distances using only the one-state graph of letters fixing the target."""
    n = len(letters[0])
    fixing = [letter for letter in letters if letter[target] == target]
    moving = [letter for letter in letters if letter[target] != target]
    if not moving:
        return [float("inf")] * n
    finish = {x for x in range(n)
              if any(letter[x] != target for letter in moving)}
    fixed_distances = {x: 1 for x in finish}
    queue = deque(finish)
    while queue:
        y = queue.popleft()
        for x in range(n):
            if x not in fixed_distances and any(letter[x] == y for letter in fixing):
                fixed_distances[x] = fixed_distances[y] + 1
                queue.append(x)
    finish_distances = [fixed_distances.get(x, float("inf")) for x in range(n)]
    reset = 1 + min(finish_distances[letter[target]] for letter in moving)
    return [min(distance, reset) for distance in finish_distances]


def generated_congruence(letters, x, y):
    n = len(letters[0])
    classes = list(range(n))
    obligations = [(x, y)]
    while obligations:
        x, y = obligations.pop()
        if classes[x] == classes[y]:
            continue
        source, destination = classes[x], classes[y]
        classes = [destination if cls == source else cls for cls in classes]
        obligations.extend((letter[x], letter[y]) for letter in letters)
    return classes


def check_example():
    letters = tuple(tuple(ord(ch) - ord("a") for ch in row)
                    for row in ("facdcaa", "acdefgb"))
    states = frozenset(range(7))
    assert all(len(distances(letters, frozenset([x]))) == 7 for x in states)
    assert min(len(set(letter)) for letter in letters) == 4
    reached = distances(letters, states)
    assert avoidance(letters, states, 0) == 12
    minimum_by_rank = {rank: min(depth for image, depth in reached.items() if len(image) == rank)
                       for rank in {len(image) for image in reached}}
    assert minimum_by_rank == {7: 0, 4: 1, 3: 4, 2: 9, 1: 17}
    merge_distance = {
        x: min(depth for image, depth in distances(letters, frozenset([0, x])).items()
               if len(image) == 1)
        for x in states - {0}
    }
    assert tuple(merge_distance[x] for x in range(1, 7)) == (6, 5, 4, 7, 8, 7)
    for rank, total in {7: 4, 4: 5, 3: 9, 2: 17}.items():
        earliest = [image for image, depth in reached.items()
                    if len(image) == rank and depth == minimum_by_rank[rank]]
        assert len(earliest) == 1
        from_image = distances(letters, earliest[0])
        partner_cost = min(depth + merge_distance[x] for image, depth in from_image.items()
                           for x in image if x != 0)
        assert minimum_by_rank[rank] + partner_cost == total
    for image, depth in reached.items():
        rank = len(image)
        if depth > 12:
            continue
        next_drop = min(d for subset, d in reached.items() if len(subset) < rank)
        from_image = distances(letters, image)
        partner_cost = min(d + merge_distance[x] for subset, d in from_image.items()
                           for x in subset if x != 0)
        assert depth + partner_cost >= next_drop
    assert {image for image, depth in reached.items() if depth <= 12 and 0 not in image} == {
        frozenset([2, 5])
    }
    assert all(len(set(generated_congruence(letters, x, y))) == 1
               for x, y in combinations(states, 2))
    print("primitive strongly connected synchronizing example: n=7, rank=4, distance=12")
    print("rank frontier: {7: 0, 4: 1, 3: 4, 2: 9, 1: 17}; no plateau certificate through depth 12")


def check_local_probe_obstruction():
    letters = ((5, 4, 1, 2, 2, 2), (0, 4, 2, 1, 0, 3))
    states = frozenset(range(6))
    target = 2
    reached = distances(letters, states)
    assert all(len(distances(letters, frozenset([x]))) == 6 for x in states)
    assert min(len(set(letter)) for letter in letters) == 4
    assert any(len(image) == 1 for image in reached)
    assert all(len(set(generated_congruence(letters, x, y))) == 1
               for x, y in combinations(states, 2))

    initial = frozenset((1, 4, 5))
    other = frozenset((0, 3, 4))
    assert {image: depth for image, depth in reached.items()
            if depth <= 4 and target not in image} == {initial: 4}
    orbit = {(target, initial)}
    queue = deque(orbit)
    while queue:
        q, current = queue.popleft()
        for letter in letters:
            image = frozenset(letter[x] for x in current)
            pair = letter[q], image
            if len(image) == len(current) and pair not in orbit:
                orbit.add(pair)
                queue.append(pair)
    assert orbit == {(target, initial), (target, other)}
    print("primitive six-state example: no local merge probe for its optimal avoiding image")


def check_formula():
    n = 4
    transformations = list(product(range(n), repeat=n))
    states = frozenset(range(n))
    pair_count = 0
    merge_count = 0
    for letters in combinations(transformations, 2):
        connected = all(len(distances(letters, frozenset([x]))) == n for x in states)
        full_images = distances(letters, states) if connected else None
        for target in states:
            predicted = pair_formula(letters, target)
            mergeable = False
            for x, value in enumerate(predicted):
                images = distances(letters, frozenset([target, x]))
                exact = min((depth for image, depth in images.items() if target not in image),
                            default=float("inf"))
                assert value == exact
                pair_count += 1
                mergeable |= x != target and any(len(image) == 1 for image in images)
            if full_images is not None:
                assert mergeable == any(target not in image for image in full_images)
                merge_count += 1
    print(f"pair formula matched {pair_count} subset-distance calculations")
    print(f"merge criterion matched {merge_count} strongly connected target cases")


if __name__ == "__main__":
    check_example()
    check_local_probe_obstruction()
    check_formula()
