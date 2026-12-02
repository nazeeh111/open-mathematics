"""Maximal number of men's stable lists embeddable in a relabeling of the XOR profile."""
import argparse
import json
from itertools import permutations
from pathlib import Path
import runpy

here = Path(__file__).resolve().parent


def embedding(lists, stop_at=None):
    n = len(lists)
    if n < 1 or n & (n-1):
        raise ValueError("expected a power of two")
    best = -1
    winner = None
    for suffix in permutations(range(1,n)):
        labels = (0,) + suffix  # a simultaneous XOR shift fixes the first woman's label
        allowed = []
        for row in lists:
            fixed = ones = 0
            for u,v in zip(row,row[1:]):
                bit = 1 << ((labels[u]^labels[v]).bit_length()-1)
                if fixed & bit and (ones ^ labels[u]) & bit:
                    break
                fixed |= bit
                ones |= bit & labels[u]
            else:
                allowed.append([a for a in range(n) if a & fixed == ones])
                continue
            allowed.append([])
        if sum(bool(a) for a in allowed) <= best:
            continue
        owner = [-1]*n
        def augment(i, seen):
            for a in allowed[i]:
                if a in seen:
                    continue
                seen.add(a)
                if owner[a]<0 or augment(owner[a],seen):
                    owner[a]=i
                    return True
            return False
        value = sum(augment(i,set()) for i in range(n))
        if value > best:
            best = value
            winner = (labels,tuple(owner))
            if value == n or stop_at is not None and value >= stop_at:
                break
    return best, winner


def check_profile(men,women):
    family = runpy.run_path(str(here/'group-cut-test.py'))['stable_family'](men,women)
    n = len(men)
    men_lists = [[j for j in row if any(p[i]==j for p in family)] for i,row in enumerate(men)]
    women_lists = [[i for i in row if any(p[i]==j for p in family)] for j,row in enumerate(women)]
    return len(family), embedding(men_lists)[0], embedding(women_lists)[0]


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('profile',nargs='?',help='complete JSON rankings, best first')
    args = parser.parse_args()
    if args.profile:
        data = json.loads(Path(args.profile).read_text())
        print(check_profile(data['men'],data['women']))
    else:
        n = 8
        results = []
        for line in (here/'latin-maximizers.txt').read_text().splitlines():
            if line.startswith('count '):
                value=int(line.split()[1])
            elif line.startswith('schedule '):
                rows=[tuple(map(int,t)) for t in line.split()[1:]]
                men=[[r[i] for r in rows] for i in range(n)]
                women=[[r.index(j) for r in rows[::-1]] for j in range(n)]
                # All round partners occur stably in a complementary-rank profile.
                results.append((value,embedding(men)[0],embedding(women)[0]))
        from collections import Counter
        print('Latin class counts (stable matchings, embedded men, embedded women)')
        print(sorted(Counter(results).items()))
        market=runpy.run_path(str(here/'splice-histories.py'))
        rows=[tuple(map(int,t)) for t in (here/'latin-connected.txt').read_text().splitlines()[-8:]]
        fields=(here/'gap-search-connected.txt').read_text().splitlines()[1].split()
        print('saturated control',check_profile(*market['profile'](rows,1,list(map(int,fields[-1])))))
