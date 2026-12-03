"""Check the change independently for every balanced assignment over a six-vertex core."""
from itertools import product
from triangle_drift import cycle_counts


def test():
    # Delete residue 0 from the Paley tournament on seven residues.
    vertices = range(1, 7)
    squares = {1, 2, 4}
    for choices in product(range(3), repeat=3):
        rows = [2, 4, 1] + [0]*6
        for i in vertices:
            u = i+2
            for j in vertices:
                if (j-i) % 7 in squares:
                    rows[u] |= 1 << (j+2)
            degree = rows[u].bit_count()
            for a in range(3):
                single = a == choices[min(i,7-i)-1]
                if single == (degree == 3):
                    rows[u] |= 1 << a
                else:
                    rows[a] |= 1 << u
        assert all(row.bit_count() == 4 for row in rows)
        base = cycle_counts(rows)
        for a in range(3):
            b, c = (a+1)%3, (a+2)%3
            other = rows.copy()
            other[a] ^= 1 << b
            other[b] ^= 1 << a
            loss = [x-y for x,y in zip(base,cycle_counts(other))]
            # Force the marked arc; record whether the path back uses another triangle edge.
            expected = [0]*10
            def visit(last, used, second):
                if rows[last] >> a & 1 and (second or last == c):
                    expected[used.bit_count()] += 1
                avail = rows[last] & ~used
                while avail:
                    step = avail & -avail
                    avail ^= step
                    visit(step.bit_length()-1, used | step, second or (last == b and step == 1 << c))
            visit(b,(1 << a) | (1 << b),False)
            assert loss == expected and loss[3] == 1
    print('27 regular extensions, 81 marked arcs, exact losses verified at all seven lengths')


if __name__ == '__main__':
    test()
