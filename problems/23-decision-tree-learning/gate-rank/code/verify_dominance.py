"""A seven-bit increasing function with a unique, strictly dominated optimal root."""
from json import dumps
from trees import bits, demand
from verify import minimum
from verify_gates import direct_primes
from verify_ranks import split


def test():
    # The four sections in the order 00,10,01,11 for bits 5,6.
    a = (7, 11, 19)
    b = (6, 9, 12, 19, 20, 24)
    c = (5, *b)
    sections = (a, c, b, (0,))
    table = tuple(int(any(x & m == m for m in sections[x >> 5])) for x in range(128))
    for x, v in enumerate(table):
        demand(all(table[x ^ i] <= v for i in bits(x)), 'decreasing edge')
    def dominates(i, j):
        return all(table[x | (1 << i)] >= table[x | (1 << j)] for x in range(128)
                   if not x & ((1 << i) | (1 << j)))
    strict = [[i for i in range(7) if dominates(i, j) and not dominates(j, i)]
              for j in range(7)]
    costs = [sum(minimum(g)[0] for g in split(table, i)) for i in range(7)]
    demand(costs == [31, 33, 31, 31, 33, 30, 28] and strict[6] == [5], 'root gap')
    demand(minimum(table)[0] == min(costs), 'optimum')
    print(dumps(dict(n=7, positive=sorted(direct_primes(table, 1)), prices=costs,
                     strictly_dominated_by=strict), sort_keys=True))


if __name__ == '__main__':
    test()
