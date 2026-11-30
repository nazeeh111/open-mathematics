from collections import deque
from itertools import combinations


def orbit(initial, letters, step):
    words = {initial: ""}
    queue = deque([initial])
    while queue:
        current = queue.popleft()
        for name, letter in zip("ABCD", letters, strict=False):
            successor = step(current, letter)
            if successor not in words:
                words[successor] = words[current] + name
                queue.append(successor)
    return words


def forward(states, letter):
    return frozenset(letter[state] for state in states)


def backward(states, letter):
    return frozenset(x for x, y in enumerate(letter) if y in states)


def covered(cover, fibers):
    return all(cover & fiber for fiber in fibers if fiber)


def minimum_cover(states, fibers):
    for size in range(1, len(states) + 1):
        for candidate in combinations(sorted(states), size):
            cover = frozenset(candidate)
            if covered(cover, fibers):
                return cover
    raise AssertionError("the full state set always covers the language")


def distinguishes(first, second, target, letters):
    pairs = orbit((first, second), letters, lambda pair, a: tuple(a[x] for x in pair))
    return any(x == target and y != target for x, y in pairs)


def congruence_from_pair(first, second, letters):
    n = len(letters[0])
    classes = list(range(n))
    queue = deque([(first, second)])
    while queue:
        first, second = queue.popleft()
        old_class = classes[second]
        new_class = classes[first]
        if old_class == new_class:
            continue
        classes = [
            new_class if current == old_class else current for current in classes
        ]
        queue.extend((a[first], a[second]) for a in letters)
    return len(set(classes))


def primitive(letters):
    return all(
        congruence_from_pair(first, second, letters) == 1
        for first, second in combinations(range(len(letters[0])), 2)
    )


def families(k):
    def up(i):
        return min(i + 1, k - 1)

    def down(i):
        return max(i - 1, 0)

    arm = tuple(range(k))
    a = tuple(k + i for i in arm) + arm
    b = tuple(map(up, arm)) + (k,) + tuple(up(i) for i in arm[1:])
    c = tuple(map(down, arm[:-1])) + (k - 1,) + tuple(map(down, arm))
    d = arm + (k,) + tuple(k + up(i) for i in arm[1:])
    return (a, b, c, d), k - 1


def verify(label, letters, target, *, rank, distance, cover_size):
    states = frozenset(range(len(letters[0])))
    assert all(
        len(orbit(frozenset({x}), letters, forward)) == len(states) for x in states
    )
    images = orbit(states, letters, forward)
    assert any(len(image) == 1 for image in images)
    assert min(len(set(letter)) for letter in letters) == rank
    word = min((w for image, w in images.items() if target not in image), key=len)
    fibers = orbit(frozenset({target}), letters, backward)
    assert len(word) == len(fibers[frozenset()])
    assert len(word) == distance
    cover = minimum_cover(states, fibers)
    assert len(cover) == cover_size
    print(f"{label} rank={rank} distance={distance} word={word} cover={sorted(cover)}")
    return fibers


def main():
    for k in range(3, 13):
        letters, target = families(k)
        fibers = verify(f"family k={k}", letters, target, rank=k, distance=2, cover_size=2)
        assert covered(frozenset({k - 1, 2 * k - 1}), fibers)
        assert primitive(letters)

    incomparable = ((4, 5, 1, 5, 2, 5, 4), (0, 0, 2, 6, 3, 1, 1))
    fibers = verify("incomparable", incomparable, 2, rank=4, distance=2, cover_size=3)
    assert covered(frozenset({0, 2, 4}), fibers)
    assert all(
        distinguishes(x, y, 2, incomparable)
        for x in range(7)
        for y in range(7)
        if x != y
    )

    pair_cover = ((1, 3, 2, 3, 1, 4), (4, 0, 5, 4, 2, 2))
    fibers = verify("pair cover", pair_cover, 2, rank=4, distance=3, cover_size=2)
    assert covered(frozenset({2, 5}), fibers)
    assert primitive(pair_cover)
    assert all(
        distinguishes(x, y, 2, pair_cover)
        for x in range(6)
        for y in range(6)
        if x != y
    )

    cerny = ((0, 1, 2, 3, 4, 5, 0), (1, 2, 3, 4, 5, 6, 0))
    verify("Cerny", cerny, 1, rank=6, distance=3, cover_size=7)

    equality = tuple(tuple(ord(c) - ord("a") for c in w) for w in ("facdcaa", "acdefgb"))
    verify("equality", equality, 0, rank=4, distance=12, cover_size=7)


if __name__ == "__main__":
    main()
