"""Finite residue checks used in the period-eight descent proof."""
from itertools import product

bad = (0, 4, 5, 6)
maps = {
    (0, 1, 2, 3): (0, 1, 2, 3),
    (0, 1, 4, 5): (0, 1, 2, 3),
    (0, 2, 4, 6): (0, 1, 2, 3),
    (0, 3, 5, 6): (0, 1, 3, 2),
}


def check():
    all_masks = {tuple(sorted((0, *selection)))
                 for selection in product((1, 6), (2, 5), (3, 4))}
    excluded = {tuple(sorted((a*i+b)%8 for i in bad))
                for a,b in [(1, 0), (1, 4), (3, 1), (5, 2)]}
    assert set(maps).isdisjoint(excluded) and set(maps) | excluded == all_masks
    for mask, values in maps.items():
        lookup = dict(zip(mask, values))
        assert set(values) == set(range(4))
        for d in range(8):
            output = {lookup[(r+d)%8] - lookup[r] + 4*((r+d)//8)
                      for r in mask if (r+d)%8 in lookup}
            assert len(output) <= 1
    for mask in excluded:
        for labels in product(range(2),repeat=4):
            h = dict(zip(mask, labels))
            def balanced(d):
                edges = [(r, (r+d)%8) for r in mask if (r+d)%8 in mask]
                if d == 4:
                    edges = [(r,s) for r,s in edges if r < s]
                return sum(h[r] == h[s] for r,s in edges)%2 == 0
            assert not all(balanced(d) for d in range(1,5))
    print("All eight normalized residue sets checked.")


if __name__ == "__main__":
    check()
