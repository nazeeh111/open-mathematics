"""Find a nontrivial two-group cut in the stable-partner lists of a small profile."""
import argparse
from itertools import permutations
import json


def find_cut(men, women, stable):
    n = len(men)
    male_path = [[w for w in partners if any(p[i] == w for p in stable)]
                 for i, partners in enumerate(men)]
    female_path = [[i for i in reversed(partners) if any(p[i] == w for p in stable)]
                   for w, partners in enumerate(women)]
    for x in range(1, 2**n-1):
        # Simultaneous exchange of both color names preserves home/away.
        if not x & 1:
            continue
        forced = {}
        for i, path in enumerate(male_path):
            colors = [x >> w & 1 for w in path]
            changes = sum(a != b for a,b in zip(colors,colors[1:]))
            if changes > 1:
                break
            if changes:
                forced[i] = colors[0]
        else:
            # The woman's path must move from men of her color to men of the other.
            # For a color-zero woman this gives implications a(previous) => a(next).
            implications = [set() for _ in men]
            for w, path in enumerate(female_path):
                if x >> w & 1:
                    path = path[::-1]
                for i,j in zip(path,path[1:]):
                    implications[i].add(j)
            zeros = {i for i,v in forced.items() if v==0}
            ones = {i for i,v in forced.items() if v==1}
            for first in range(n):
                if first in zeros:
                    continue
                group = ones | {first}
                todo = list(group)
                while todo:
                    extra = implications[todo.pop()] - group
                    group.update(extra)
                    todo.extend(extra)
                if len(group)<n and group.isdisjoint(zeros):
                    return sorted(group), [w for w in range(n) if x >> w & 1]
    return None


def stable_family(men,women):
    people = range(len(men))
    return [p for p in permutations(people) if all(
        women[w].index(i) > women[w].index(p.index(w))
        for i in people for w in men[i][:men[i].index(p[i])])]


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('profile',help='JSON object with best-first men and women rankings')
    args = parser.parse_args()
    with open(args.profile) as source:
        data = json.load(source)
    men,women = data['men'],data['women']
    n=len(men)
    if len(women)!=n or any(sorted(row)!=list(range(n)) for row in men+women):
        parser.error('expected two complete strict ranking arrays')
    matches=stable_family(men,women)
    print('stable matchings',len(matches),'cut',find_cut(men,women,matches))
