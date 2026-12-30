"""Join two copies of the same strip into one disk for two boxes.

Coordinates are lower-left cell labels. The default quarter-turn join
has a single common edge. The other two poses are the remaining joint
placements supporting two targets in the M=105 census. The first strip
is fixed throughout. Pass the output to walk.py for physical replay.
"""
import argparse
import json
import two


def placements(m):
    return [(1,1,3*m+1,2*m), (2,1,3*m,2*m+2), (3,1,-2*m,3*m+1)]


def move(pose, cell):
    turns, sign, dx, dy = pose
    x,y = cell
    y *= sign
    for _ in range(turns):
        x,y = -y,x
    return x+dx,y+dy


def generate(m, turns=1):
    if turns not in (1,2,3):
        raise ValueError('expected 1, 2 or 3 quarter turns')
    first = two.generate(m)['pieces'][0]
    pose = placements(m)[turns-1]
    second = [move(pose,x) for x in first]
    # The first square has lower-left label (0,1).
    targets = [
        [[1,1,3*m-1], [[[0,1,0],[1,1,0],[0,0,0]]]],
        [[1,2,2*m-1], [[[0,0,1],[0,0,0],[1,0,1]]]]
    ]
    return dict(pieces=[first+second], targets=targets)


def image(m,wide,x,y,X,Y):
    if not wide:
        a=[(0,1),(1,1),(1,0),(0,0)]
        return (*a[Y%4],X-1) if x else (X,2-Y,0)
    b=[(0,0),(1,0),(1,1),(1,2),(0,2),(0,1)]
    if y>=2:
        return (*b[X%6],Y-2)
    if x==0:
        return (Y-1,0,1-X)
    if y==0:
        return (0,X-1,1-Y)
    return (Y-1,X-1,0)


def formulas(m):
    """Return the two explicit vertex maps on the quarter-turn disk.

    The outer dictionary is indexed by the three box dimensions. Each
    entry maps an integer paper vertex to an integer spatial vertex.
    """
    out={}
    first=two.generate(m)['pieces'][0]
    for wide in (False,True):
        length=(2 if wide else 3)*m-1
        size=(1,2 if wide else 1,length)
        vertices={}
        for x,y in first:
            for X,Y in ((x,y),(x+1,y),(x,y+1),(x+1,y+1)):
                p=(X,Y)
                q=(3*m+2-Y,2*m+X)
                a,b,z=image(m,wide,x,y,X,Y)
                target=(a,2-b,length-z) if wide else (1-a,b,length-z)
                for v,u in ((p,(a,b,z)),(q,target)):
                    if vertices.setdefault(v,u)!=u:
                        raise ValueError('inconsistent vertex')
        out[size]=vertices
    return out

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('M', type=int)
    parser.add_argument('--turns', type=int, choices=(1,2,3), default=1)
    parser.add_argument('--expand-large', action='store_true')
    args=parser.parse_args()
    if 12*args.M-2>3_000_000 and not args.expand_large:
        parser.error('use --expand-large to expand more than three million squares')
    try:
        out=generate(args.M,args.turns)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(out,separators=(',',':')))
