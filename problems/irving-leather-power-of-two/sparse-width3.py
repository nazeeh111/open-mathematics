"""Verify the independent width-three ceiling and the small chain-length lemma."""
from itertools import combinations_with_replacement, permutations
from math import prod
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def four_person_chains():
    cycles = [c for k in (2, 3, 4) for c in permutations(range(4), k)
              if c[0] == min(c)]
    counts = [0] * 7

    def visit(current, seen, earlier, depth):
        counts[depth] += 1
        for cycle in cycles:
            if earlier.isdisjoint(cycle):
                continue
            nxt = current[:]
            added = set()
            for i, man in enumerate(cycle):
                nxt[man] = current[cycle[i-1]]
                added.add((man, nxt[man]))
            if seen.isdisjoint(added):
                visit(nxt, seen | added, set(cycle), depth + 1)

    visit(list(range(4)), set(enumerate(range(4))), set(range(4)), 0)
    assert counts == [1, 20, 182, 582, 408, 48, 0]
    return counts


def main():
    print("Four-person shared-man chain prefixes:", *four_person_chains(), flush=True)
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 268
    checked = 0
    for r in range(29):
        count = 0
        for lengths in combinations_with_replacement(range(1, r+1), 3):
            if sum(lengths) != r or prod(x+1 for x in lengths) <= limit:
                continue
            run = subprocess.run([HERE / 'sparse-width3.local', str(limit), *map(str, lengths)],
                                 check=True, text=True, capture_output=True)
            outcome, _, residual = run.stdout.split()
            assert outcome == 'pass' and residual == '0'
            count += 1
        checked += count
        if count:
            print("Rotations, chain triples checked:", r, count, flush=True)
    print("Chain triples checked in total:", checked)
    print("Upper bound for normalized rotation-poset width at most three:", limit)


if __name__ == "__main__":
    main()
