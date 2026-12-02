"""Reproduce the order-four maximum via rotation histories and blocking pairs."""
from collections import Counter
from itertools import permutations


ORDER = 4
PEOPLE = range(ORDER)
MATCHINGS = tuple(permutations(PEOPLE))


def one_cycle(current, following):
    changed = {i for i in PEOPLE if current[i] != following[i]}
    if not changed:
        return None
    start = min(changed)
    reached = {start}
    i = current.index(following[start])
    while i != start:
        reached.add(i)
        i = current.index(following[i])
    return frozenset(changed) if reached == changed else None


def ideals(supports):
    constraints = [(i, j) for j, later in enumerate(supports)
                   for i, earlier in enumerate(supports[:j]) if earlier & later]
    return sum(all(not (mask >> j & 1) or mask >> i & 1 for i, j in constraints)
               for mask in range(1 << len(supports)))


def complete_list(encounters, reverse=False):
    ordered = list(dict.fromkeys(encounters))
    if reverse:
        ordered.reverse()
    return tuple(ordered + [i for i in PEOPLE if i not in ordered])


def normalized_rankings(history):
    men = tuple(complete_list(matching[i] for matching in history) for i in PEOPLE)
    women = tuple(complete_list((matching.index(j) for matching in history), reverse=True)
                  for j in PEOPLE)
    return men, women


def stable_family(men, women):
    return tuple(matching for matching in MATCHINGS if not any(
        men[i].index(j) < men[i].index(matching[i])
        and women[j].index(i) < women[j].index(matching.index(j))
        for i in PEOPLE for j in PEOPLE))


def main():
    steps = {matching: [(following, support) for following in MATCHINGS
                        if (support := one_cycle(matching, following)) is not None]
             for matching in MATCHINGS}
    histogram = Counter()
    examples = {}

    def visit(history, seen, supports):
        count = ideals(supports)
        profile = normalized_rankings(history)
        family = stable_family(*profile)
        if count != len(family):
            raise AssertionError((history, count, family))
        histogram[count] += 1
        examples.setdefault(count, (profile, family))
        for following, support in steps[history[-1]]:
            additions = {(i, following[i]) for i in support}
            if seen.isdisjoint(additions):
                visit(history + (following,), seen | additions, supports + (support,))

    initial = tuple(PEOPLE)
    visit((initial,), set(enumerate(initial)), ())
    best = max(histogram)
    (men, women), stable = examples[best]
    print("histories:", sum(histogram.values()))
    print("histogram (ideals, histories):", sorted(histogram.items()))
    print("maximum:", best)
    print("men:", men)
    print("women:", women)
    print("stable matchings:", stable)


if __name__ == "__main__":
    main()
