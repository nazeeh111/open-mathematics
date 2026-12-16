"""Independent finite checks of Direct.Chain on general CNFs.

The first L bits give the original assignment. The next L label the
literal occurrences. Bit 2L is the shared zero. Truth tables are packed
into integers, including every possible value of every auxiliary bit.
"""
from itertools import product
from unittest import TestCase, main


def formulas(length):
    if not length:
        yield ()
        return
    literals = list(product(range(min(length, 2)), range(2)))
    for word in product(literals, repeat=length):
        for cuts in product(range(2), repeat=length-1):
            slate = []
            start = 0
            for j, stop in enumerate((*cuts, 1)):
                if stop:
                    slate.append(word[start:j+1])
                    start = j+1
            yield tuple(slate)


def links(f):
    length = sum(map(len, f))
    z = 2 * length
    out = [((z, 0),)*3, ((z, int(() in f)),)*3]
    slot = length
    for clause in f:
        for j, literal in enumerate(clause):
            before = (z, 1) if j == 0 else (slot, 0)
            after = z if j+1 == len(clause) else slot+1
            out.append((before, literal, (after, 1)))
            slot += 1
    return out


def literal_masks(n):
    full = (1 << (1 << n))-1
    masks = {}
    for variable in range(n):
        run = 1 << variable
        negative = full // ((1 << run)+1)
        masks[variable, 0] = negative
        masks[variable, 1] = full ^ negative
    return masks


def accepted(triples, masks):
    answer = -1
    for a, b, c in triples:
        answer &= masks[a] | masks[b] | masks[c]
    return answer


def project(table, length):
    for j in range(2*length, length-1, -1):
        table |= table >> (1 << j)
    return table & ((1 << (1 << length))-1)


def bit(x, literal):
    return (x >> literal[0]) & 1 == literal[1]


def activate(f, length, x):
    slot = length
    assignment = x
    for clause in f:
        live = True
        for literal in clause:
            if live:
                assignment |= 1 << slot
            live = live and not bit(x, literal)
            slot += 1
    return assignment


class GeneralCNF(TestCase):
    def test_fibers(self):
        examples = cells = 0
        for length in range(5):
            masks = literal_masks(2*length+1)
            for f in formulas(length):
                original = 0
                rows = links(f)
                self.assertEqual(len(rows), length+2)
                table = accepted(rows, masks)
                for x in range(1 << length):
                    valid = all(any(bit(x, ell) for ell in c) for c in f)
                    original |= int(valid) << x
                    y = activate(f, length, x)
                    self.assertEqual((table >> y) & 1, valid)
                self.assertEqual(project(table, length), original)
                # Duplicate empty clauses keep the same literal length.
                self.assertEqual(accepted(links(((),)+f+((),)), masks), 0)
                examples += 2
                cells += 2 * (1 << (2*length+1))
        self.assertEqual(examples, 4678)
        self.assertEqual(cells, 2 * (2 + 2*8 + 32*32 + 256*128 + 2048*512))

    def test_bad_guards(self):
        f = (((0, 0),), ((0, 1),))
        masks = literal_masks(5)
        rows = links(f)
        self.assertEqual(accepted(rows, masks), 0)
        # Dropping both sentinel constraints allows a false positive.
        self.assertNotEqual(accepted(rows[2:], masks), 0)
        # A guard at a clause boundary must request a fresh search.
        before, a, after = rows[-1]
        self.assertEqual(before, (4, 1))
        rows[-1] = ((3, 0), a, after)
        self.assertNotEqual(accepted(rows, masks), 0)
        self.assertEqual(accepted(links(((),)), literal_masks(1)), 0)
        self.assertNotEqual(accepted(links(((),))[:1], literal_masks(1)), 0)

    def test_many_occurrences(self):
        f = (tuple((0, 0) for _ in range(4095))+((0, 1),), ((0, 1),))
        rows = links(f)
        self.assertEqual(len(rows), 4099)
        for x in (0, 1):
            y = activate(f, 4097, x)
            self.assertEqual(all(any(bit(y, t) for t in row) for row in rows),
                             bool(x))


if __name__ == "__main__":
    main()
