"""Check width reduction and the phase invariant against independent grid transitions."""
from itertools import product
import unittest

from frontier import frontier_maximum
from period import fitting_height, reduce_width


def arrangements(height, a, b):
    if not height:
        yield ()
    for typ in (a, b):
        if typ <= height:
            for rest in arrangements(height - typ, a, b):
                yield (typ, *rest)


def phase_pair(bands, a, b):
    result = []
    for size, width in ((a, b), (b, a)):
        runs = []
        for typ, phase in bands:
            if typ == size:
                runs.append(phase)
                if len(runs) >= width and runs[-width:] == [phase] * width:
                    del runs[-width:]
        result.append(tuple(runs))
    return tuple(result)


def cross_cut(bands, cut, a, b):
    # Continuing tiles fix their exact vertical bands. Refill each entire gap
    # independently, following the definition of a full unit column.
    gap = 0
    choices = []
    for typ, phase in bands:
        width = a * b // typ
        if phase == cut % width:
            gap += typ
            continue
        choices.append([tuple((s, cut % (a*b//s)) for s in seq)
                        for seq in arrangements(gap, a, b)])
        choices.append([((typ, phase),)])
        gap = 0
    choices.append([tuple((s, cut % (a*b//s)) for s in seq)
                    for seq in arrangements(gap, a, b)])
    for parts in product(*choices):
        yield tuple(mark for part in parts for mark in part)


def reachable(graph, start):
    seen = {start}
    pending = [start]
    while pending:
        for dest in graph[pending.pop()]:
            if dest not in seen:
                seen.add(dest)
                pending.append(dest)
    return seen


class PeriodTests(unittest.TestCase):
    def test_compaction(self):
        for a in range(1, 9):
            for b in range(1, 10):
                for h in range(60):
                    expected = max(i*a+j*b for i in range(h//a+1)
                                   for j in range(h//b+1) if i*a+j*b <= h)
                    self.assertEqual(fitting_height(h, a, b), expected)

    def test_phase_classes(self):
        for a,b,height in ((2,3,5),(2,3,6),(2,3,8),(2,3,12),(3,4,7)):
            words = [tuple(zip(seq, phases)) for seq in arrangements(height,a,b)
                     for phases in product(*(range(a*b//s) for s in seq))]
            # A full unchanged arrangement can wait to any desired clock phase.
            # Union over cuts gives exactly the transitions attainable after waiting.
            forward = {word:set() for word in words}
            backward = {word:set() for word in words}
            classes = {}
            for word in words:
                classes.setdefault(phase_pair(word,a,b), set()).add(word)
                for cut in range(a*b):
                    for new in cross_cut(word,cut,a,b):
                        forward[word].add(new)
                        backward[new].add(word)
            for group in classes.values():
                start = next(iter(group))
                self.assertEqual(group, reachable(forward,start))
                self.assertEqual(group, reachable(backward,start))

    def test_reduced_core(self):
        for h,a,b in ((5,2,3),(6,2,3),(5,3,4),(3,2,3),(4,1,3)):
            W = 10**8+17
            core = reduce_width(W,h,a,b)
            self.assertGreater(core.removed_periods,0)
            self.assertEqual(core.width + core.removed_periods*a*b,W)
            self.assertEqual(frontier_maximum(W,h,a,b),
                             frontier_maximum(core.width,core.height,a,b)+core.tile_credit)
        core = reduce_width(10**4000, 2, 3, 4)
        self.assertEqual((core.height,core.tile_credit),(0,0))
        core = reduce_width(2**1024,6,2,3)
        self.assertGreater(core.removed_periods,2**1000)


if __name__ == '__main__':
    unittest.main()
