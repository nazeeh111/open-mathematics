"""Finite checks of the fixed-priority selector obstruction."""
import itertools
import unittest


def prefix(order, count):
    pairs = []
    reps = {}
    for i, j in order:
        pairs.append((i, j))
        reps.setdefault(j, i)
        if len(reps) == count:
            return pairs, reps
    raise ValueError("order visits too few columns")


def decode(raw):
    # XOR two three-bit shares, then apply a nonuniform surjection.
    return min((raw >> 3) ^ (raw & 7), 3)


class PriorityWitness(unittest.TestCase):
    def test_surjectivity_after_one_pin(self):
        for bit, value in itertools.product(range(6), range(2)):
            self.assertEqual({decode(z) for z in range(64) if (z >> bit) & 1 == value},
                             set(range(4)))

    def test_negative_event_and_shallow_completions(self):
        raw_mass = [sum(decode(z) == i for z in range(64)) for i in range(4)]
        edges = list(itertools.product(range(4), range(3)))
        # Includes repeated representatives, column-major and interleaved order.
        for order in (edges, sorted(edges, key=lambda edge: edge[::-1]),
                      edges[::4] + edges[1::4] + edges[2::4] + edges[3::4]):
            pairs, reps = prefix(order, 2)
            h = min(set(range(4)) - set(reps.values()))
            forced = {h, *reps.values()}
            satellite_order = sorted(forced) + sorted(set(range(4)) - forced)
            masses = dict(zip(satellite_order, sorted(raw_mass)))
            self.assertLessEqual(4 * sum(masses[i] for i in forced), 64 * len(forced))
            columns = list(reps)
            count_good = count_negative = 0
            for rows in itertools.product(range(1, 8), repeat=4):
                def active(i, j):
                    return (rows[i] >> j) & 1
                if any(active(h, j) or not active(reps[j], j) for j in columns):
                    continue
                count_good += 1
                for sat in itertools.product(range(4), repeat=2):
                    selected = dict(zip(columns, sat))
                    def valid(selection):
                        return any(active(i, j) and i in (h, selection[j]) for i, j in pairs)
                    if not valid(selected):
                        count_negative += masses[sat[0]] * masses[sat[1]]
                    for j in columns:
                        self.assertTrue(valid(selected | {j: reps[j]}))
            self.assertGreater(count_good, 0)
            self.assertGreater(count_negative, 0)
