"""Check the high-count representatives by direct matching enumeration and identify XOR relatives."""
from itertools import combinations, permutations
from pathlib import Path

here = Path(__file__).resolve().parent
ids = list(range(8))


def is_xor(s):
    # Identify the shores using one factor. A regular elementary abelian order-eight group
    # then gives the translation action of F_2^3, independent of rank order.
    maps = {tuple(s[0].index(w) for w in p) for p in s}
    return (len(maps) == 8
            and all(a[a[i]] == i for a in maps for i in ids)
            and all(tuple(a[x] for x in b) in maps for a in maps for b in maps))


def deletion_coverage(s):
    if is_xor(s):
        return 'xor'
    for a,b in combinations(ids,2):
        for i,j in combinations(ids,2):
            if s[a][i] == s[b][j] and s[a][j] == s[b][i]:
                switched=[list(row) for row in s]
                for t in [a,b]:
                    switched[t][i],switched[t][j]=switched[t][j],switched[t][i]
                if is_xor(switched):
                    return 'single_trade'
    return 'outside'


def stable_count(s):
    men=list(zip(*s))
    women=[[row.index(w) for row in reversed(s)] for w in ids]
    assert all(sorted(r) == ids for r in men + women)
    return sum(all(women[w].index(m) > women[w].index(p.index(w))
                   for m in ids for w in men[m][:men[m].index(p[m])])
               for p in permutations(ids))


if __name__=='__main__':
    for line in (here/'latin-maximizers.txt').read_text().splitlines():
        fields=line.split()
        if fields[0]=='count':
            value=int(fields[1]); index=0
        if fields[0]=='schedule':
            s=[tuple(map(int,r)) for r in fields[1:]]
            index+=1
            assert stable_count(s) == value
            family=deletion_coverage(s)
            print(value, index, family, 'deletions_covered', 0 if family=='outside' else 8, flush=True)
