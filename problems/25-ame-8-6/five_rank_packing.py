"""Finite checks supporting the five-trit rank packing bound."""
from itertools import combinations

def check():
    # Lines in the affine plane over F3 avoiding the deleted origin.
    points = [(a,b) for a in range(3) for b in range(3) if (a,b) != (0,0)]
    triples = [{i for i,(x,y) in enumerate(points) if (a*x+b*y)%3 == h}
               for a,b in [(0,1),(1,0),(1,1),(1,2)] for h in (1,2)]
    assert all(len(t) == 3 for t in triples)
    assert all(len(t & u) <= 1 for t,u in combinations(triples,2))
    assert all(sum(i in t for t in triples) == 3 for i in range(8))
    assert 10*25**2 > 7*29**2
    assert len(list(combinations(points,5))) - len(triples) == 48
    return triples

if __name__ == '__main__':
    for t in check():
        print(*sorted(t))
