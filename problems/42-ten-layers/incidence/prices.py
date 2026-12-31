"""An optional arithmetic audit of the nine-wire hand proof."""
from functools import lru_cache
from itertools import combinations_with_replacement


def pair(x, y):
    a, b = x
    c, d = y
    return (min(a, c), b+d), (a+c, min(b, d))


@lru_cache(maxsize=None)
def successors(types, bound):
    """Return all multiset images under a matching, with idle sites allowed."""
    if not types:
        return {()}
    images = set()
    x = types[0]
    for i in range(len(types)):
        changed = (x,) if not i else pair(x, types[i])
        if any(sum(z) < bound for z in changed):
            continue
        rest = types[1:] if not i else types[1:i]+types[i+1:]
        for tail in successors(rest, bound):
            images.add(tuple(sorted(tail+changed)))
    return images


def audit_prices():
    closure = [{(1, 1)}]
    for _ in range(3):
        available = closure[-1]
        after = set(available)
        for x, y in combinations_with_replacement(available, 2):
            after.update(pair(x, y))
        closure.append(after)
    assert len(closure[3]) == 20

    def partners(x, time, minimum):
        return {y for y in closure[time]
                if all(sum(z) >= minimum for z in pair(x, y))}

    for x in closure[3]:
        if sum(x) < 5:
            assert not partners(x, 3, 7)
    assert not partners((1, 1), 2, 5)
    assert partners((1, 2), 2, 5) == partners((2, 1), 2, 5) == {(2, 2)}
    special = {(2, 4), (4, 2)}
    assert partners((1, 4), 3, 7) == partners((4, 1), 3, 7) == special
    assert all(x == y and x in {(1, 4), (4, 1), (2, 2)}
               for x, y in combinations_with_replacement(closure[2], 2)
               if special.intersection(pair(x, y)))

    first = ((1, 1),) + ((1, 2),)*4 + ((2, 1),)*4
    histories = {first}
    counts = []
    for threshold in (0, 5, 7):
        histories = {child for state in histories for child in successors(state, threshold)}
        counts.append(len(histories))
    successors.cache_clear()
    assert counts == [45, 20, 0]
    return counts


if __name__ == "__main__":
    print("Numbers of multisets after layers 2, 3, 4", audit_prices())
