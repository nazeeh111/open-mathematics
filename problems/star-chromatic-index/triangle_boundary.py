"""Check the five-color triangle lemma on abstract subcubic exterior boundaries."""
from itertools import combinations, permutations, product

old = set(range(5))
pairs = ((1,2),(2,0),(0,1))
shapes = [tuple(frozenset(s) for k in range(3)
                for s in combinations(sorted(old-{i}), k)) for i in range(3)]


def matching(lists):
    return any(all(c in allowed for c, allowed in zip(choice, lists))
               for choice in permutations(range(5), 3))


def works(flanks, links):
    active = [set(f) - {0,1,2} for f in flanks]
    for (i,j), colors in zip(pairs, links):
        if i not in flanks[j]:
            active[i] -= colors
        if j not in flanks[i]:
            active[j] -= colors
    for k,(i,j) in enumerate(pairs):
        for h in old - flanks[i] - flanks[j]:
            banned = (flanks[k] if h == k else active[k]) | {h,k} | links[k]
            if len(old - banned) >= 2:
                return True
    return False


if __name__ == '__main__':
    easy = checked = 0
    for flanks in product(*shapes):
        if matching([old-flanks[i]-flanks[j] for i,j in pairs]):
            easy += 1
            continue
        options = []
        for i,j in pairs:
            shared = sorted(flanks[i] & flanks[j])
            options.append([set(s) for k in range(len(shared)+1)
                            for s in combinations(shared,k)])
        for links in product(*options):
            if any(links[i] & links[j] for i,j in pairs):
                continue
            assert works(flanks, links), (flanks,links)
            checked += 1
    print(f'All-fresh assignment handles {easy} flank triples; checked {checked} remaining boundary cases.')
