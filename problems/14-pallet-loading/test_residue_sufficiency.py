"""Check all residue-compatible two-cell vacancy sets for the 14 by 25 pallet."""

from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path
import unittest


def tile_complement(width, height, a, b, holes):
    """Try both whole-tile orientations at the first remaining cell."""
    options = [[] for _ in range(width * height)]
    for w, h in ((a, b), (b, a)):
        for y in range(height - h + 1):
            for x in range(width - w + 1):
                anchor = y * width + x
                options[anchor].append(sum(
                    ((1 << w) - 1) << (anchor + dy * width) for dy in range(h)
                ))
    full = (1 << (width * height)) - 1

    @lru_cache(None)
    def search(mask):
        if mask == full:
            return True
        free = full ^ mask
        anchor = (free & -free).bit_length() - 1
        return any(mask & tile == 0 and search(mask | tile) for tile in options[anchor])

    return search(sum(1 << (x + width * y) for x, y in holes))


class ResidueSufficiencyTests(unittest.TestCase):
    def test_signed_placements_inside_punctured_board(self):
        witness = json.loads(Path(__file__).with_name("signed-14x13.json").read_text())
        width, height = witness["pallet"]
        self.assertEqual((width, height), (14, 13))
        holes = {tuple(point) for point in witness["holes"]}
        self.assertEqual(holes, {(5, 4), (8, 8)})
        weights = [0] * (width * height)
        self.assertEqual(len(witness["placements"]), 45)
        for x, y, w, h, sign in witness["placements"]:
            self.assertIn((w, h), ((4, 3), (3, 4)))
            self.assertIn(sign, (-1, 1))
            self.assertTrue(0 <= x <= width - w and 0 <= y <= height - h)
            for i in range(x, x + w):
                for j in range(y, y + h):
                    self.assertNotIn((i, j), holes)
                    weights[i + width * j] += sign
        for j in range(height):
            for i in range(width):
                self.assertEqual(weights[i + width * j], int((i, j) not in holes))
        self.assertFalse(tile_complement(width, height, 3, 4, holes))

    def test_compatible_residue_tables_do_not_imply_a_packing(self):
        # With only two vacancies, no boundary cell can be vacant. Its
        # incident boundary tile then covers the first three layers.
        core = product(range(3, 14 - 3), range(3, 25 - 3))
        compatible = []
        for pair in combinations(core, 2):
            mod3 = {(x % 3, y % 3) for x, y in pair}
            mod4 = {(x % 4, y % 4) for x, y in pair}
            if mod4 != {(0, 0), (1, 0)}:
                continue
            if mod3 in ({(0, 0), (1, 0)}, {(2, 1), (2, 2)}):
                compatible.append(pair)
        self.assertEqual(len(compatible), 9)
        self.assertIn(((4, 12), (9, 12)), compatible)
        for holes in compatible:
            self.assertFalse(tile_complement(14, 25, 3, 4, holes))


if __name__ == "__main__":
    unittest.main()
