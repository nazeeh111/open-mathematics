"""Integer upper bounds at order eight by the number of length-two rotations."""
from functools import cache
from itertools import combinations_with_replacement, permutations


def four_person_bounds():
    """Maximum number of long moves, by swap count, in no-repeat schedules."""
    order = 4
    initial = tuple(range(order))
    maximum_long = [-1] * 7
    cycles = [cycle for size in (2, 3, 4)
              for cycle in permutations(range(order), size)
              if cycle[0] == min(cycle)]

    def extend(matching, visited, swaps, long_moves):
        maximum_long[swaps] = max(maximum_long[swaps], long_moves)
        for cycle in cycles:
            following = list(matching)
            for i, man in enumerate(cycle):
                following[man] = matching[cycle[(i + 1) % len(cycle)]]
            additions = {(man, following[man]) for man in cycle}
            if visited.isdisjoint(additions):
                extend(tuple(following), visited | additions,
                       swaps + (len(cycle) == 2), long_moves + (len(cycle) > 2))

    extend(initial, set(enumerate(initial)), 0, 0)
    return tuple(1 + count for count in maximum_long)


def six_person_bound(swaps):
    """Count long-only antichains with the residual participation budget."""
    count = (30 - 2 * swaps) // 3
    return 1 + 2 * count - (count % 4 != 0)


def upper_bound(swaps, four):
    long_count = (56 - 2 * swaps) // 3
    empty = (1 + long_count // 2) * (1 + (long_count + 1) // 2)

    @cache
    def incidence(degree_i, degree_j):
        low = max(0, degree_i + degree_j - swaps)
        high = min(degree_i - 1, degree_j - 1, 6)
        return max((6 * four[x] + 2 * x + x // 2 for x in range(low, high + 1)),
                   default=-1)

    best = -1
    for degrees in combinations_with_replacement(range(swaps), swaps):
        if sum(degrees) % 2:
            continue
        if any(sum(degrees[-k:]) > k * (k - 1) + sum(min(value, k) for value in degrees[:-k])
               for k in range(1, swaps + 1)):
            continue
        units = 12 * sum(six_person_bound(value) for value in degrees)
        for i, degree in enumerate(degrees):
            if degree:
                options = sorted(incidence(degree, other) for j, other in enumerate(degrees)
                                 if j != i)
                units += sum(options[-degree:])
        best = max(best, units)
    return empty + best // 12


if __name__ == "__main__":
    four = four_person_bounds()
    print("Four-person bounds by swap count:", *four)
    for swaps in range(10):
        print(f"swaps={swaps} upper={upper_bound(swaps, four)}")
