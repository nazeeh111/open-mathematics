"""Recover maximal rotation chains for the complete gap-profile records."""
from itertools import permutations
from pathlib import Path

HERE = Path(__file__).resolve().parent
N = 8
IDS = range(N)
PERMS = list(permutations(IDS))
INVERSES = [tuple(p.index(w) for w in IDS) for p in PERMS]


def profile(rounds, omit, gaps):
    missing = rounds[omit]
    base = rounds[:omit] + rounds[omit+1:]
    men = [[p[i] for p in base] for i in IDS]
    women = [[p.index(w) for p in base[::-1]] for w in IDS]
    for i, w in enumerate(missing):
        men[i].insert(gaps[i], w)
        women[w].insert(7 if gaps[i] == 8 else 7-gaps[i], i)
    return men, women


def moves(rounds, omit, gaps, expected):
    men, women = profile(rounds, omit, gaps)
    rank = [[row.index(w) for w in IDS] for row in men]
    female = [[row.index(i) for i in IDS] for row in women]
    stable = []
    for p, inverse in zip(PERMS, INVERSES):
        if all(female[w][i] > female[w][inverse[w]]
               for i in IDS for w in men[i][:rank[i][p[i]]]):
            score = tuple(rank[i][p[i]] for i in IDS)
            stable.append((sum(score), score, p))
    assert len(stable) == expected
    stable.sort()
    _, state, previous = stable[0]
    supports = []
    for _, candidate, p in stable[1:]:
        if all(a <= b for a, b in zip(state, candidate)):
            changed = {i for i in IDS if previous[i] != p[i]}
            i = min(changed)
            cycle = []
            while i not in cycle:
                cycle.append(i)
                i = previous.index(p[i])
            assert set(cycle) == changed and i == cycle[0]
            supports.append(sum(1 << j for j in changed))
            state, previous = candidate, p
    return supports


def main():
    xor = [tuple(i^t for i in IDS) for t in IDS]
    connected = [tuple(map(int,x)) for x in
                 (HERE/'latin-connected.txt').read_text().splitlines()[-8:]]
    # Include all representatives above the connected order-eight maximum.
    for line in (HERE/'latin-maximizers.txt').read_text().splitlines():
        if line.startswith('schedule '):
            rounds = [tuple(map(int, row)) for row in line.split()[1:]]
            assert len(rounds) == 8
            print(''.join(str(next(t for t,p in enumerate(rounds) if p[i] == w))
                          for i in IDS for w in IDS))
    for key, seed in [('xor',xor), ('connected',connected)]:
        for line in (HERE/f'gap-search-{key}.txt').read_text().splitlines():
            fields = line.split()
            for j in (4, 6, 8):
                path = moves(seed,int(fields[0]),list(map(int,fields[j+1])),int(fields[j]))
                print('history',len(path),*path)


if __name__ == '__main__':
    main()
