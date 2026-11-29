from dataclasses import replace
from itertools import combinations
import unittest

from defect_family import construct, verify


class DefectFamilyTests(unittest.TestCase):
    def test_small_packings_expand_to_disjoint_tiles_and_separated_vacancies(self):
        for exponent in range(3):
            with self.subTest(exponent=exponent):
                packing = construct(exponent)
                a, b = packing.a, packing.b
                root = packing.parts[-1]
                actual_tiles = []
                declared_vacancies = set()
                stack = [(0, 0, len(packing.parts) - 1)]
                while stack:
                    x, y, index = stack.pop()
                    part = packing.parts[index]
                    if part.children:
                        stack.extend(
                            (x + dx, y + dy, child) for dx, dy, child in part.children
                        )
                    elif part.tile is None:
                        declared_vacancies.add((x, y))
                    else:
                        w, h = part.tile
                        actual_tiles.extend(
                            (x + dx, y + dy, w, h)
                            for dx in range(0, part.width, w)
                            for dy in range(0, part.height, h)
                        )

                board = bytearray(root.width * root.height)
                for x, y, w, h in actual_tiles:
                    self.assertIn((w, h), ((a, b), (b, a)))
                    self.assertTrue(0 <= x <= root.width - w)
                    self.assertTrue(0 <= y <= root.height - h)
                    for dy in range(y, y + h):
                        for dx in range(x, x + w):
                            cell = dy * root.width + dx
                            self.assertFalse(board[cell])
                            board[cell] = 1
                vacancies = {
                    (index % root.width, index // root.width)
                    for index, cell in enumerate(board) if not cell
                }
                count = 1 << exponent
                self.assertEqual(vacancies, declared_vacancies)
                self.assertEqual(len(vacancies), count)
                self.assertEqual(verify(packing), (len(actual_tiles), count))
                self.assertEqual({(x % a, y % a) for x, y in vacancies},
                                 {(0, j) for j in range(count)})
                self.assertEqual({(x % b, y % b) for x, y in vacancies},
                                 {(i, 0) for i in range(count)})
                for (x, y), (other_x, other_y) in combinations(vacancies, 2):
                    self.assertGreaterEqual(abs(x - other_x), a)
                    self.assertGreaterEqual(abs(y - other_y), b)

    def test_large_instance_stays_symbolic(self):
        exponent = 256
        packing = construct(exponent)
        a, b = packing.a, packing.b
        root = packing.parts[-1]
        count = 1 << exponent
        seed = 2 * a * b + 1
        self.assertEqual(root.width, b + count * (seed - b))
        self.assertEqual(root.height, -a + count * (seed + a))
        self.assertEqual(len(packing.parts), 9 + 2 * exponent)
        self.assertEqual(verify(packing), ((root.width * root.height - count) // (a * b), count))

    def test_verifier_rejects_overlapping_children(self):
        packing = construct(0)
        root = packing.parts[-1]
        root = replace(root, children=(root.children[0], *root.children))
        with self.assertRaisesRegex(ValueError, "overlapping"):
            verify(replace(packing, parts=(*packing.parts[:-1], root)))


if __name__ == "__main__":
    unittest.main()
