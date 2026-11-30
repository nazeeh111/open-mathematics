"""Construct the pulling path from the flat-annulus proof using row incidences."""
import argparse


def construct(m, height):
    if m < 4 or height < 1:
        raise ValueError("the polygon must have at least four sides and at least one band")
    def vertex(row, i):
        return row*m+(i % m)
    bases = []
    full = set()
    for row in range(height):
        band = []
        for i in range(m):
            a,b = vertex(row,i),vertex(row,i+1)
            c,d = vertex(row+1,i),vertex(row+1,i+1)
            band.extend((frozenset((a,b,c)),frozenset((b,c,d))))
        full.update(f for f in band if 0 not in f)
        if row == 0:
            bases.extend(band[1:2*m-2])
            exit_edge = m-2
        else:
            start = 2*exit_edge
            bases.extend(band[start:]+band[:start])
            exit_edge = (exit_edge-1) % m
    v = vertex(height,exit_edge)
    fan = [frozenset((v,vertex(height,exit_edge+i),vertex(height,exit_edge+i+1)))
           for i in range(1,m-1)]
    full.update(fan)
    bases.extend(fan)
    assert len(bases)==len(set(bases)) and set(bases)==full
    cells = [f|{0} for f in bases]
    assert all(len(t)==4 for t in cells)
    assert all(len(a&b)==3 for a,b in zip(cells,cells[1:]))
    return cells


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--size',nargs=2,type=int,metavar=('RIM','BANDS'))
    args=parser.parse_args()
    if args.size:
        print(' '.join(str(sorted(t)) for t in construct(*args.size)))
    else:
        for m in range(4,25):
            for height in range(1,20):
                construct(m,height)
        print("399 strip sizes passed, including the first band, the top fan and all band transitions")
