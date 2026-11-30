"""Check the surface by constructing its gluings and tracing the actual boundary cycles."""
import json
from collections import Counter, defaultdict
from pathlib import Path
import unittest

from one_vacancy import find_hole


class StableSurfaceTests(unittest.TestCase):
    def test_surface_with_correct_normalized_euler_characteristic(self):
        data = json.loads(Path(__file__).with_name("surface-13x13.json").read_text())
        words = data["boundary_rectangles"]
        self.assertEqual(words, [[13, -13], [3, 4], [4, 3], [1, 1]])
        disks = [(axis, seq) for axis, seq, copies in data["disks"] for _ in range(copies)]
        self.assertEqual(len(disks), 36)
        seams = [defaultdict(list), defaultdict(list)]
        for disk, (axis, seq) in enumerate(disks):
            self.assertIn(axis, (0, 1))
            self.assertTrue(all(0 <= i < 8 for i in seq))
            # A disk maps to its generator's circle iff its boundary sums to zero.
            self.assertEqual(sum((-1)**(i % 2) * words[i//2][axis] for i in seq), 0)
            for offset, (i, j) in enumerate(zip(seq, seq[1:] + seq[:1])):
                key = (i, j) if axis == 0 else (j, i ^ 1)
                seams[axis][key].append((disk, offset))

        def next_arc(disk, offset):
            return disk, (offset + 1) % len(disks[disk][1])

        successor = {}
        neighbors = defaultdict(set)
        self.assertEqual(seams[0].keys(), seams[1].keys())
        for key, horizontal in seams[0].items():
            vertical = seams[1][key]
            self.assertEqual(len(horizontal), len(vertical))
            for u, v in zip(horizontal, vertical):
                successor[u] = next_arc(*v)
                successor[v] = next_arc(*u)
                neighbors[u[0]].add(v[0])
                neighbors[v[0]].add(u[0])
        self.assertEqual(sum(map(len, seams[0].values())), 64)
        self.assertEqual(set(successor), set(successor.values()))
        component = {}
        for disk in range(len(disks)):
            if disk not in component:
                pending = [disk]
                while pending:
                    current = pending.pop()
                    if current not in component:
                        component[current] = disk
                        pending.extend(neighbors[current])

        seen = set()
        degrees = Counter()
        boundaries = Counter()
        for start in successor:
            if start in seen:
                continue
            current = start
            length = 0
            while current not in seen:
                seen.add(current)
                disk, offset = current
                axis, seq = disks[disk]
                nxt = successor[current]
                next_axis, next_seq = disks[nxt[0]]
                self.assertEqual(next_axis, 1 - axis)
                self.assertEqual(next_seq[nxt[1]], seq[offset] ^ axis)
                current = nxt
                length += 1
            self.assertEqual(current, start)
            self.assertEqual(length % 4, 0)
            degrees[disks[start[0]][1][start[1]]//2] += length//4
            boundaries[component[start[0]]] += 1
        self.assertEqual([degrees[i] for i in range(4)], [2, 14, 14, 2])
        topology = []
        for root, boundary_count in boundaries.items():
            ds = [seq for i, (_, seq) in enumerate(disks) if component[i] == root]
            chi = len(ds) - sum(map(len, ds))//2
            genus = (2 - boundary_count - chi)//2
            self.assertEqual(chi, 2 - 2*genus - boundary_count)
            topology.append((chi, genus, boundary_count))
        self.assertEqual(sorted(topology), [(-12,4,6), (-12,4,6), (-4,1,4)])
        self.assertIsNone(find_hole(13,13,3,4))


if __name__ == "__main__":
    unittest.main()
