"""Exact best genuinely changed single list on either shore of the connected seed."""
from itertools import permutations
from pathlib import Path

here = Path(__file__).resolve().parent
rounds = [[int(x) for x in line] for line in (here / 'latin-connected.txt').read_text().splitlines()[-8:]]
ids = range(8)
men = list(zip(*rounds))
women = [[r.index(w) for r in reversed(rounds)] for w in ids]


def changes(fixed, editable):
    # editable[j] is the ranking of participants from the fixed shore.
    pref = [[lst.index(j) for j in ids] for lst in fixed]
    rev = [[lst.index(i) for i in ids] for lst in editable]
    gain = [[[0] * 256 for m in ids] for j in ids]
    for p in permutations(ids):
        inv = [p.index(j) for j in ids]
        forbidden = [0] * 8
        offending = set()
        for i in ids:
            for j in fixed[i][:pref[i][p[i]]]:
                forbidden[j] |= 1 << i
                if rev[j][i] < rev[j][inv[j]]:
                    offending.add(j)
        if len(offending) > 1:
            continue
        for j in (offending or ids):
            gain[j][inv[j]][forbidden[j]] += 1

    results = []
    for j in ids:
        for row in gain[j]:
            for i in ids:
                for s in range(256):
                    if s >> i & 1:
                        row[s] += row[s ^ (1 << i)]
        any_order, changed = [0] * 256, [-10**6] * 256
        for s in range(1,256):
            rank = 8 - s.bit_count()
            for i in ids:
                if s >> i & 1:
                    suffix = s ^ (1 << i)
                    base = gain[j][i][suffix]
                    any_order[s] = max(any_order[s], any_order[suffix] + base)
                    tail = changed if i == editable[j][rank] else any_order
                    changed[s] = max(changed[s], tail[suffix] + base)
        results.append(changed[-1])
    return results


if __name__ == '__main__':
    print('changed woman only', *changes(men, women))
    print('changed man only', *changes(women, men))
