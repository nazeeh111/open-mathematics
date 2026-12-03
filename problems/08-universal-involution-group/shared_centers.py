"""Check the rank-three and adjacent identities used in the first conjugator equation."""
from itertools import permutations, product

from adjacent_relative_table import candidate_table
from first_residual_module import Group


def check_rank_three():
    group = Group()
    mul = group.multiply

    def bracket(x, y):
        xy = mul(x, y)
        return mul(xy, xy)

    def subgroup(marks):
        reached = {0}
        queue = [0]
        for x in queue:
            for y in marks:
                z = mul(x, y)
                if z not in reached:
                    reached.add(z)
                    queue.append(z)
        return reached

    marks = (1, 2, 3)
    center = {x for x in range(2048) if all(mul(x, y) == mul(y, x) for y in marks)}
    pairs = [bracket(bracket(x, y), bracket(x, z)) for x, y, z in permutations(marks)]
    fourth = [bracket(bracket(bracket(w, x), y), z) for w, x, y, z in product(marks, repeat=4)]
    assert len(center) == 8 and subgroup(pairs) == subgroup(fourth) == center
    x, y, z = marks
    triples = [bracket(bracket(x,y),z), bracket(bracket(y,z),x), bracket(bracket(z,x),y)]
    assert mul(mul(triples[0], triples[1]), triples[2]) in center


def check_adjacent():
    table, _ = candidate_table()

    def bracket(x, y):
        return x[::-1] + y[::-1] + x + y

    def endpoint(word):
        state = 0
        for mark in word:
            state = table[state][mark]
        return state

    t, x, y, d = [(i,) for i in range(4)]
    for i, j, k in permutations((x, y, d)):
        assert endpoint(bracket(t, bracket(bracket(i, j), bracket(i, k)))) == 0
    lhs = bracket(t, bracket(bracket(x, d), y))
    rhs = bracket(bracket(bracket(t, d), x), y)
    assert endpoint(lhs) == endpoint(rhs) == 102


if __name__ == '__main__':
    check_rank_three()
    check_adjacent()
    print('Verified the three central generators, the shared-center guards and the transfer identity.')
