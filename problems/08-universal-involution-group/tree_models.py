"""Check the three-generator identities used in the commutator reductions."""

from collections import deque
from itertools import product

from residual_words import IDENTITY, load_rank_three_model


def check_three_generator_rules():
    multiply = load_rank_three_model()
    marks = [(1 << i, 0, 0, 0, 0) for i in range(3)]

    def bracket(x, y):
        xy = multiply(x, y)
        return multiply(xy, xy)

    a, b, c = marks
    assert bracket(bracket(a, b), bracket(a, c)) == bracket(
        bracket(bracket(b, a), c), a
    )
    for word in product(marks, repeat=5):
        value = word[0]
        for mark in word[1:]:
            value = bracket(value, mark)
        assert value == IDENTITY

    # In the quotient imposing [a,b]=[[a,c],b]=1, check [[b,c],a]=1.
    relators = [bracket(a, b), bracket(bracket(a, c), b)]
    normal = {IDENTITY}
    pending = deque(normal)
    while pending:
        x = pending.popleft()
        conjugates = (multiply(t, multiply(x, t)) for t in marks)
        multiples = (multiply(t, x) for t in relators)
        for y in (*conjugates, *multiples):
            if y not in normal:
                normal.add(y)
                pending.append(y)
    assert bracket(bracket(b, c), a) in normal
