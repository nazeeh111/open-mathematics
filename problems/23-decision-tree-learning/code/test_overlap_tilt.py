"""Exact transcript-law check for the activation argument on four toy blocks."""
from collections import Counter
from fractions import Fraction
from itertools import product
import unittest


# Blocks 0,1 are rows and 2,3 are columns. Row i covers element i;
# column j's eligible row symbol is j-2. The universe and symbol set have size 4.
BLOCKS = range(4)
WORDS = range(8)
DEPTH = 10


def symbol(word):
    # This map stays balanced after any single raw-bit pin.
    mask = word >> 2
    return (word & 3) ^ (3 * mask)


def next_action(history, row_first):
    """A partial certified search with input-dependent query order."""
    pins = [[] for _ in BLOCKS]
    for block, bit, answer in history:
        pins[block].append((bit, answer))
    known = {block: symbol(sum(value << bit for bit, value in pins[block]))
             for block in BLOCKS if len(pins[block]) == 3}
    if any(known.get(i) == j - 2 and known.get(j) == i
           for i in (0, 1) for j in (2, 3)):
        return 'witness'
    depth = len(history)
    if depth == DEPTH:
        return 'deep'
    if depth >= 6 and history[-1][2]:
        return 'abstain'
    first = 0 if row_first else 2
    if not history:
        return first, 0
    second = (2 if row_first else 0) + history[0][2]
    order = [first, second] + [i for i in BLOCKS if i not in (first, second)]
    if depth == 1:
        return second, 1
    if depth == 2 and history[-1][2]:
        return order[-1], 2
    # Finish the first pair before turning to the remaining possible pairs.
    block = next(i for i in order if len(pins[i]) < 3)
    bit = next(b for b in range(3) if all(p != b for p, _ in pins[block]))
    return block, bit


def allowed(block, word, active):
    if block < 2:
        return all(symbol(word) != other - 2 for other in active if other >= 2)
    return all(symbol(word) != other for other in active if other < 2)


def uniform_law(row_first):
    """Enumerate ordinary raw inputs; also compute their density after tilting."""
    counts, weighted = Counter(), Counter()
    for words in product(WORDS, repeat=4):
        seen = set()
        history = ()
        density = Fraction(1)
        while True:
            action = next_action(history, row_first)
            if isinstance(action, str):
                break
            block, bit = action
            answer = (words[block] >> bit) & 1
            if block not in seen:
                compatible = [w for w in WORDS if (w >> bit) & 1 == answer]
                admissible = [w for w in compatible if allowed(block, w, seen)]
                if words[block] in admissible:
                    density *= Fraction(len(compatible), len(admissible))
                else:
                    density = Fraction(0)
                seen.add(block)
            history += ((block, bit, answer),)
        counts[history, action] += Fraction(1, 8**4)
        weighted[history, action] += density / 8**4
    return counts, weighted


def lazy_law(row_first):
    """Draw one fair pin, then the whole residual block, only on first access."""
    terminals = Counter()

    def visit(history, words, mass):
        action = next_action(history, row_first)
        if isinstance(action, str):
            terminals[history, action] += mass
            return
        block, bit = action
        if block in words:
            answer = (words[block] >> bit) & 1
            visit(history + ((block, bit, answer),), words, mass)
            return
        for answer in (0, 1):
            candidates = [w for w in WORDS
                          if (w >> bit) & 1 == answer and allowed(block, w, words)]
            assert len(candidates) >= 2  # At least half of the four residual words.
            for word in candidates:
                active = words | {block: word}
                assert not any(symbol(active[i]) == j - 2 and symbol(active[j]) == i
                               for i in (0, 1) if i in active
                               for j in (2, 3) if j in active)
                visit(history + ((block, bit, answer),), active,
                      mass / (2 * len(candidates)))

    visit((), {}, Fraction(1))
    return terminals


class OverlapTilt(unittest.TestCase):
    def test_adaptive_likelihood_and_failure(self):
        for row_first in (False, True):
            with self.subTest(row_first=row_first):
                uniform, weighted = uniform_law(row_first)
                tilted = lazy_law(row_first)
                self.assertEqual(sum(uniform.values()), 1)
                self.assertEqual(sum(tilted.values()), 1)
                self.assertEqual(weighted, tilted)
                failure = deep = Fraction(0)
                for (history, label), prob in uniform.items():
                    mass = tilted[history, label]
                    active_count = len({block for block, _, _ in history})
                    self.assertLessEqual(mass, 2**active_count * prob)
                    self.assertEqual(prob, Fraction(1, 2**len(history)))
                    if len(history) == DEPTH:
                        deep += prob
                    if label == 'abstain':
                        failure += prob
                    if label == 'witness':
                        self.assertEqual(mass, 0)
                self.assertTrue(all(any(label == end for _, label in uniform)
                                    for end in ('witness', 'deep', 'abstain')))
                leaf_tail = Fraction(len(uniform), 2**DEPTH)
                self.assertLessEqual(deep, leaf_tail)
                density_cap = max(tilted[t] / p for t, p in uniform.items())
                self.assertEqual(density_cap, Fraction(8, 3))
                self.assertGreater(1 / density_cap - leaf_tail, 0)
                self.assertGreaterEqual(failure, 1 / density_cap - leaf_tail)
                self.assertGreater(Fraction(1, 16) - deep, 0)
                self.assertGreaterEqual(failure, Fraction(1, 16) - deep)
                self.assertGreaterEqual(failure, Fraction(1, 16) - leaf_tail)
