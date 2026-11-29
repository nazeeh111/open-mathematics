"""Verify equality and inequality connectors for the width-five terminals."""

import argparse
from collections import defaultdict
from itertools import permutations, product

from betweenness import directed_edges, orders, projected_order


def connector_edges(gap):
    width = 10 + gap
    for row in range(3):
        for column in range(4, 5 + gap):
            cell = row * width + column
            yield cell, cell + 1
        if row < 2:
            for column in range(5, 5 + gap):
                cell = row * width + column
                yield cell, cell + width


def embed(order, width, offset, transform):
    flip_rows, flip_columns, invert_ranks = (bool(transform & mask) for mask in (1, 2, 4))
    sequence = []
    for cell in reversed(order) if invert_ranks else order:
        row, column = divmod(cell, 5)
        if flip_rows:
            row = 2 - row
        if flip_columns:
            column = 4 - column
        sequence.append(row * width + offset + column)
    return sequence


def embedded_orders(local_orders, gap, transform, full_states, left_transform):
    width = 10 + gap
    for (left_id, left), (right_id, right) in product(enumerate(local_orders), repeat=2):
        first = embed(left, width, 0, left_transform)
        second = embed(right, width, 5 + gap, transform)
        if full_states:
            choice = left_id, right_id
        else:
            choice = int(projected_order(left)[0] == 0), int(projected_order(right)[0] == 0)
        yield choice, list(zip(first, first[1:])) + list(zip(second, second[1:]))


def relations(local_orders, gap, transform, fixed_signs=None, full_states=False, left_transform=0):
    width = 10 + gap
    edges = list(connector_edges(gap))
    fixed = [] if fixed_signs is None else [
        (a, b) if sign == "+" else (b, a)
        for (a, b), sign in zip(edges, fixed_signs, strict=True)
    ]
    by_signs = defaultdict(dict)
    for choice, comparisons in embedded_orders(local_orders, gap, transform, full_states, left_transform):
        for stack in orders(width, comparisons + fixed):
            rank = {cell: index for index, cell in enumerate(stack)}
            signs = "".join("+" if rank[a] < rank[b] else "-" for a, b in edges)
            witnesses = by_signs[signs]
            count, _ = witnesses.get(choice, (0, None))
            witnesses[choice] = count + 1, stack
    return by_signs


def check_known(local_orders, gap):
    equal = {(0, 0), (1, 1)}
    unequal = {(0, 1), (1, 0)}
    if gap == 1:
        cases = [(0, "---++--+", equal), (3, "---+-+++", unequal)]
    else:
        cases = [
            (transform, "".join("+" if bits >> index & 1 else "-" for index in range(13)), expected)
            for transform, masks, expected in (
                (4, (564, 2656, 2846, 3892, 6196), equal),
                (7, (414, 1460, 3574, 3888), unequal),
            )
            for bits in masks
        ]
    width = 10 + gap
    for transform, signs, expected in cases:
        result = relations(local_orders, gap, transform, signs)
        assert result.keys() == {signs}
        choices = result[signs]
        assert choices.keys() == expected
        print(f"3 x {width}, transform {transform}, connector {signs}")
        for choice, (count, witness) in sorted(choices.items()):
            print(f"  {choice[0]}{choice[1]}: {count} valid stack(s)")
            if gap == 1:
                named = ("ABC"[cell // width] + str(cell % width) for cell in witness)
                print("   ", " ".join(named))


def census(local_orders, gap, full_states):
    bijections = {
        frozenset(enumerate(mapping)): f"bijection {mapping}"
        for mapping in permutations(range(3))
    }
    universe = frozenset(product(range(3), repeat=2))
    full_relations = bijections | {
        universe - pairs: f"complement of {description}"
        for pairs, description in bijections.items()
    }
    for transform in range(8):
        results = relations(local_orders, gap, transform, full_states=full_states)
        print(f"3 x {10 + gap}, transform {transform}: {len(results)} realizable connectors")
        for signs, choices in sorted(results.items()):
            if full_states:
                description = full_relations.get(frozenset(choices))
                if description:
                    print(f"  {signs}: {description}")
            elif choices.keys() in ({(0, 0), (1, 1)}, {(0, 1), (1, 0)}):
                print(f"  {signs}: {sorted(choices)}")


def check_independent(local_orders):
    all_binary = set(product(range(2), repeat=2))
    expected = {24, 31, 35, 36, 109, 182, 195, 196, 248, 255}
    retained = set(product((0, 2), repeat=2))
    for left in (0, 2):
        for right in range(8):
            results = relations(local_orders, 1, right, left_transform=left)
            independent = [signs for signs, choices in results.items() if choices.keys() == all_binary]
            masks = {
                sum(1 << index for index, sign in enumerate(signs) if sign == "+")
                for signs in independent
            }
            assert masks == (expected if (left, right) == (0, 7) else set())
            for signs in independent:
                full = relations(local_orders, 1, right, signs, full_states=True, left_transform=left)
                assert full[signs].keys() == retained
            print(f"left {left}, right {right}: binary-independent masks {sorted(masks)}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--two", action="store_true", help="verify the nine width-twelve connectors")
    mode.add_argument("--independent", action="store_true", help="check all one-column independent joins")
    mode.add_argument("--census", type=int, choices=(0, 1, 2), help="exhaust all connectors for this gap")
    parser.add_argument("--full-states", action="store_true", help="classify all three local stacks in a census")
    args = parser.parse_args()
    if args.full_states and args.census is None:
        parser.error("--full-states requires --census")
    local_orders = list(orders(5, directed_edges()))
    assert len(local_orders) == 3
    if args.independent:
        check_independent(local_orders)
    elif args.census is None:
        check_known(local_orders, 2 if args.two else 1)
    else:
        census(local_orders, args.census, args.full_states)


if __name__ == "__main__":
    main()
