"""Enumerate candidate residual supports when six pair values are missing."""
from collections import Counter
from itertools import combinations, permutations, product

pairs=list(combinations(range(4),2))
cuts=[((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]

def projection(w,ij):
    return tuple(w[i] for i in ij)

def possible(words):
    for side,other in cuts:
        for a,b in ((side,other),(other,side)):
            rows={}
            for w in words:
                rows.setdefault(projection(w,a),set()).add(projection(w,b))
            if len(rows)!=6 or any(len(r)<2 for r in rows.values()):
                return False
            if any(len(x&y)==1 for x,y in combinations(rows.values(),2)):
                return False
    return True

def candidates(sizes):
    # On two ternary alphabets, the forbidden pairs are a perfect matching.
    # Relabel each later ternary alphabet to make its matching to the first
    # ternary alphabet the identity.
    first=sizes.index(3)
    free=[ij for ij in pairs if sizes[ij[0]]==sizes[ij[1]]==3 and first not in ij]
    for matchings in product(permutations(range(3)),repeat=len(free)):
        rules=dict(zip(free,matchings))
        for j in range(first+1,4):
            rules[first,j]=range(3)
        words=[w for w in product(*(range(s) for s in sizes))
               if all(w[j]!=p[w[i]] for (i,j),p in rules.items())]
        yield words

if __name__=='__main__':
    hist=Counter()
    tested=0
    for words in candidates((3,3,3,3)):
        hist[len(words)]+=1
        for m in (12,13):
            for support in combinations(words,m):
                tested+=1
                assert not possible(support)
    assert sum(hist.values())==216 and tested==6
    print('216 normalized matching patterns; six candidate supports; all excluded.')
