"""Integer checks of the detector twirl and the canonical commuting POVM."""
from itertools import product

# Gaussian integers are stored as pairs of ordinary integers.
PHASE = ((1,0),(0,1),(-1,0),(0,-1))
CELLS = tuple(product(range(4),repeat=2))


def add(x,y):
    return (x[0]+y[0],x[1]+y[1])


def mul(x,y):
    return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])


def conj(x):
    return (x[0],-x[1])


def twirl(diagonal):
    """Sum atoms of a phase measurement, scaled by 4*number of phases."""
    g = [[(0,0)]*16 for _ in range(16)]
    for tail in product(PHASE,repeat=3):
        x = ((1,0),)+tail
        ray = [mul(mul(x[a],conj(x[b])),diagonal[b]) for a,b in CELLS]
        for i,left in enumerate(ray):
            for j,right in enumerate(ray):
                g[i][j] = add(g[i][j],mul(left,conj(right)))
    return g


def main():
    rows = [(0,0,0,0),(0,2,1,3),(0,0,2,2),(0,2,3,1)]
    phases = [tuple(PHASE[i] for i in row) for row in rows]
    totals = [[(0,0)]*16 for _ in range(16)]
    for label in phases:
        effect = twirl(label)
        for i,(a,b) in enumerate(CELLS):
            for j,(c,d) in enumerate(CELLS):
                expected = (0,0)
                if a==b and c==d:
                    expected = mul(label[b],conj(label[d]))
                elif i==j:
                    expected = (1,0)
                assert effect[i][j] == mul((64,0),expected)
                totals[i][j] = add(totals[i][j],effect[i][j])
        for other in phases:
            amplitude = sum(mul(conj(x),y)[0] for x,y in zip(label,other))
            imaginary = sum(mul(conj(x),y)[1] for x,y in zip(label,other))
            assert (amplitude,imaginary) == ((4 if label==other else 0),0)
    assert all(totals[i][j] == ((256 if i==j else 0),0)
               for i in range(16) for j in range(16))
    print("All four phase-measurement effects and completeness verified in 256 entries each.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    main()
