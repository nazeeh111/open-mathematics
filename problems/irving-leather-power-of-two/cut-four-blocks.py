"""Order-eight four-swap cuts with component size at most four on both sides."""
from functools import cache
from itertools import combinations, permutations, product


def dominates(high, low):
    return all(a >= b for a, b in zip(high, low))


def pareto(vectors):
    keep = []
    for candidate in sorted(set(vectors), key=sum, reverse=True):
        if not any(dominates(other, candidate) for other in keep):
            keep.append(candidate)
    return tuple(keep)


@cache
def local_tables(n, forbidden):
    moves = [cycle for s in range(2, n + 1) for cycle in permutations(range(n), s)
             if cycle[0] == min(cycle)]
    initial = tuple(range(n))
    tables = set()

    # Explicitly enumerate the at most 64 subsets of a local rotation history.
    def histories(current, seen, supports):
        histogram = [0] * (1 << n)
        requirements = [sum(1 << i for i, prev in enumerate(supports[:j]) if prev & s)
                        for j, s in enumerate(supports)]
        for ideal in range(1 << len(supports)):
            men = 0
            for j, agents in enumerate(supports):
                if ideal >> j & 1:
                    if requirements[j] & ~ideal:
                        break
                    men |= agents
            else:
                histogram[men] += 1
        for i in range(n):
            for allowed in range(1 << n):
                if allowed >> i & 1:
                    histogram[allowed] += histogram[allowed ^ (1 << i)]
        tables.add(tuple(histogram))
        for cycle in moves:
            following = list(current)
            for i, man in enumerate(cycle):
                following[man] = current[cycle[(i + 1) % len(cycle)]]
            new = {(man, following[man]) for man in cycle}
            if seen.isdisjoint(new):
                histories(tuple(following), seen | new,
                          supports + (sum(1 << man for man in cycle),))

    histories(initial, set(enumerate(initial)) | set(forbidden), ())
    return pareto(tables)


@cache
def boundary(block):
    n = len(block)
    forbidden = tuple((i, j) for i, a in enumerate(block) for j, b in enumerate(block)
                      if (a ^ 1) == b)
    allowed = [sum(1 << i for i, a in enumerate(block) if mask >> (a // 2) & 1)
               for mask in range(16)]
    return pareto(tuple(table[s] for s in allowed) for table in local_tables(n, forbidden))


def partitions():
    people = set(range(8))
    for a in combinations(range(8), 4):
        b = tuple(sorted(people - set(a)))
        if a < b:
            yield a, b
    for small in combinations(range(8), 2):
        rest = people - set(small)
        for a in combinations(sorted(rest), 3):
            b = tuple(sorted(rest - set(a)))
            if a < b:
                yield a, b, small


def main():
    all_tables = set()
    n = 0
    for partition in partitions():
        n += 1
        for factors in product(*(boundary(block) for block in partition)):
            values = list(factors[0])
            for factor in factors[1:]:
                values = [a*b for a, b in zip(values, factor)]
            all_tables.add(tuple(values))
    frontier = pareto(all_tables)
    maximum = max(sum(a[15 ^ mask] * b[mask] for mask in range(16))
                  for a in frontier for b in frontier)
    print("partitions:", n)
    print("distinct product tables after block-level domination:", len(all_tables))
    print("undominated product tables:", len(frontier))
    print("largest complementary sum:", maximum)
    for side in frontier:
        if any(sum(side[15 ^ mask]*b[mask] for mask in range(16))==maximum for b in frontier):
            print("first maximizing boundary:", side)
            break

if __name__ == '__main__':
    main()
