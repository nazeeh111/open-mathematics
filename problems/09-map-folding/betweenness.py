"""Check the width-five ternary gadget and its width-ten composition."""

from collections import defaultdict
from itertools import product

from strip_join import hinges


ROWS = ("-+-+", "-+-+", "-+++")
SEAMS = ("-+-+-", "+-++-")
TERMINALS = (0, 2, 4)


def directed_edges():
    for row, signs in enumerate(ROWS):
        for column, sign in enumerate(signs):
            left = 5 * row + column
            right = left + 1
            yield (left, right) if sign == "+" else (right, left)
    for row, signs in enumerate(SEAMS):
        for column, sign in enumerate(signs):
            upper = 5 * row + column
            lower = upper + 5
            yield (upper, lower) if sign == "+" else (lower, upper)


def orders(width, comparisons):
    """Generate every noncrossing stack respecting the directed comparisons."""
    size = 3 * width
    predecessors = [0] * size
    for first, second in comparisons:
        predecessors[second] |= 1 << first
    incident = [[] for _ in range(size)]
    for first, second, side in hinges(3, width):
        incident[first].append((second, side))
        incident[second].append((first, side))
    pending = [[] for _ in range(4)]
    stack = []

    def visit(used):
        if len(stack) == size:
            yield tuple(stack)
            return
        for cell, neighbors in enumerate(incident):
            if used >> cell & 1 or predecessors[cell] & ~used:
                continue
            if any(used >> other & 1 and pending[side][-1] != cell
                   for other, side in neighbors):
                continue
            for other, side in neighbors:
                if used >> other & 1:
                    pending[side].pop()
                else:
                    pending[side].append(other)
            stack.append(cell)
            yield from visit(used | 1 << cell)
            stack.pop()
            for other, side in neighbors:
                if used >> other & 1:
                    pending[side].append(cell)
                else:
                    pending[side].pop()

    yield from visit(0)


def projected_order(stack):
    return tuple(cell for cell in stack if cell in TERMINALS)


def joined_choices(local_stacks, rotate):
    by_join = defaultdict(set)
    for left, right in product(local_stacks, repeat=2):
        first = [(cell // 5) * 10 + cell % 5 for cell in left]
        if rotate:
            second = [(2 - cell // 5) * 10 + 9 - cell % 5 for cell in right]
        else:
            second = [(cell // 5) * 10 + 5 + cell % 5 for cell in right]
        constraints = list(zip(first, first[1:])) + list(zip(second, second[1:]))
        choice = projected_order(left), projected_order(right)
        for stack in orders(10, constraints):
            rank = {cell: index for index, cell in enumerate(stack)}
            joins = "".join(
                "+" if rank[10 * row + 4] < rank[10 * row + 5] else "-"
                for row in range(3)
            )
            by_join[joins].add(choice)
    return by_join


def main():
    local_stacks = list(orders(5, directed_edges()))
    projections = {projected_order(order) for order in local_stacks}
    assert len(local_stacks) == 3
    assert projections == {TERMINALS, TERMINALS[::-1]}
    print("3 x 5: 3 valid stacks; terminal orders 0<2<4 and 4<2<0")

    expected = set(product(projections, repeat=2))
    rotated = joined_choices(local_stacks, rotate=True)
    same_orientation = joined_choices(local_stacks, rotate=False)
    for join in ("+++", "---"):
        assert rotated[join] == expected
        print(f"3 x 10: rotated second block with {join} join realizes all four pairs")
    assert all(choices != expected for choices in same_orientation.values())
    print("3 x 10: an unrotated second block has no join realizing all four pairs")


if __name__ == "__main__":
    main()
