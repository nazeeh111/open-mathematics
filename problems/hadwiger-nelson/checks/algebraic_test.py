"""Small exact tests for the algebraic marginal hierarchy."""
from fractions import Fraction
from itertools import product
from pathlib import Path
from collections import Counter
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'search'))
from algebraic import directions, levels, require, trial


def direct(v,p,D):
    """Direct rational long division of x^2+y^2-D^2, independent of the key."""
    d = len(p)-1
    f = [Fraction(0)]*(2*d-1)
    f[0] -= D*D
    for z in (v[:d],v[d:]):
        for i,x in enumerate(z):
            for j,y in enumerate(z):
                f[i+j] += x*y
    while len(f)>d:
        c = f[-1]/p[-1]
        for j in range(d+1):
            f[-j-1] -= c*p[-j-1]
        require(f.pop()==0, "division")
    return not any(f)


def main():
    # Include nonmonic, reducible and cubic polynomials.
    for p,h,D in [((-3,0,4),2,2), ((-2,3,2),2,2), ((-1,2,0,2),1,1)]:
        vs = set(directions(p,D,h))
        all_vectors = product(range(-h,h+1), repeat=2*(len(p)-1))
        require(vs=={v for v in all_vectors if direct(v,p,D)}, "missed direction")
    tested = Counter()
    for row,_,adj,c in levels(2,6):
        require(c is not None and all(c[i]!=c[j] for i,A in enumerate(adj) for j in A),
                "six-label check")
        tested[len(c)] += 1
    require(tested == {13:11,41:3,73:2}, "changed finite prefix")
    require(any(c is None for *_,c in levels(2,2)), "missing triangle")
    # An explicit Moser spindle within a larger quartic example.
    p = (4,0,-7,0,1)
    r,points,adj,c = trial(p,24,34,2,3,True)
    require(c is None and len(points)==451 and r['edges']==1920, "quartic graph")
    dirs = directions(p,24,34,True)
    require(len(dirs)==30 and all(direct(v,p,24) for v in dirs), "quartic norms")
    def pair(a,b,c,d):
        return points.index((0,a,0,b,c,0,d,0))
    sub = [pair(*t) for t in ((0,0,0,0),(60,-12,0,0),(30,-6,12,0),
           (30,-6,-12,0),(50,-10,28,-8),(16,-4,24,-4),(34,-6,4,-4))]
    edges = [(i,j) for i,u in enumerate(sub) for j,v in enumerate(sub) if i<j and v in adj[u]]
    require(len(edges)==11 and len(set(sub))==7,"spindle")
    for c in product(range(3),repeat=7):
        require(any(c[i]==c[j] for i,j in edges),"spindle three-colouring")
    _,_,_,six = trial(p,24,34,2,6,True)
    require(six is not None and all(six[i]!=six[j] for i,A in enumerate(adj) for j in A),
            "quartic assignment")
    print("Algebraic tests passed on 16 small graphs, 30 directions and the 451-vertex quartic graph.")
    print("A seven-point subgraph rejects all 2187 three-label assignments.")


if __name__ == '__main__':
    main()
