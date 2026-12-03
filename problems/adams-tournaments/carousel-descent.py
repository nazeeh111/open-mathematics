"""Binomial coefficients of carousel reversal differences and a failed refinement."""
from itertools import permutations
from math import comb
from pathlib import Path

folder = Path(__file__).resolve().parent


def invert(values, a, b):
    return sum((-1)**(a+b-i-j) * comb(a, i) * comb(b, j) * values[i, j]
               for i in range(a+1) for j in range(b+1))


def main():
    counts = {}
    for line in (folder/'carousel-descent-lengthcounts.txt').read_text().splitlines():
        n, t, *by_length = map(int, line.split())
        counts[t-1, n//2-t] = [0]*3 + by_length

    def at(row, length):
        return row[length] if length < len(row) else 0

    for length in (4, 6, 8, 10):
        values = {key: at(row, length) + at(row, length+1)
                  for key, row in counts.items()}
        coefficients = {}
        print('paired lengths', length, length+1)
        for s in range(length-1):
            row = []
            for a in range(s+1):
                b = s-a
                c = invert(values, a, b)
                coefficients[a, b] = c
                row.append(c)
            print(s, *row)
            assert min(row) >= 0
            if s == length//2-1:
                assert min(row) > 0
        for (a, b), v in values.items():
            assert v == sum(comb(a, i)*comb(b, j)*c
                            for (i, j), c in coefficients.items() if i <= a and j <= b)

    all_lengths = {}
    for line in (folder/'carousel-descent-counts.txt').read_text().splitlines():
        n, t, forward, back, sign = line.split()
        a, b = int(t)-1, int(n)//2-int(t)
        all_lengths[a, b] = int(back) - int(forward) + 1
        assert sign == 'negative'
    inv = [invert(all_lengths, a, b) for a, b in all_lengths]
    assert min(inv) > 0
    print('all-length coefficient tests', len(inv), 'minimum', min(inv))

    # Independent path enumeration in switched parity order on nine vertices.
    def arc(i, j):
        return (i < j) == (i % 2 == j % 2)
    required = {(5,), (7, 6), (8,)}
    for start, end in ((0, 4), (4, 0)):
        interior = [i for i in range(9) if i not in (start, end)]
        total = 0
        for size in range(len(interior)+1):
            for middle in permutations(interior, size):
                word = (start, *middle, end)
                if not all(arc(i, j) for i, j in zip(word, word[1:])):
                    continue
                runs = set()
                run = []
                for v in word:
                    if v > 4:
                        run.append(v)
                    elif run:
                        runs.add(tuple(run))
                        run.clear()
                total += (runs == required)
        print('fixed exterior runs', start, end, total)


if __name__ == '__main__':
    main()
