"""Independent geometric replay. Standard library, no imports from the generator.

Check square geometry on four actual corners and enumerate all boundary
squares of the solid. Also exports a chart-free certificate with one marked
face per connected component for walk.py.
"""
import argparse
import json
from collections import defaultdict


def check(ok, why):
    if not ok:
        raise ValueError(why)


def add(a,b):
    return tuple(x+y for x,y in zip(a,b))


def polygon(cells):
    """An oriented boundary made of one simple polygon and no other edges."""
    boundary = set()
    for i,j in cells:
        corners = [(i,j), (i+1,j), (i+1,j+1), (i,j+1)]
        for a,b in zip(corners, corners[1:]+corners[:1]):
            if (b,a) in boundary:
                boundary.remove((b,a))
            else:
                check((a,b) not in boundary, "multiple squares")
                boundary.add((a,b))
    nxt = dict(boundary)
    check(nxt and len(nxt)==len(boundary) and set(nxt)==set(nxt.values()),
          "invalid boundary or point pinch")
    root = min(nxt)
    p = root
    area = 0
    while p in nxt:
        q = nxt.pop(p)
        area += p[0]*q[1]-p[1]*q[0]
        p = q
    check(not nxt and p==root and area==2*len(cells), "hole, slit or disconnected piece")
    return len(boundary)


def triangles(t,n):
    # Walk n steps on each layer, including one step over the thin side.
    t %= 2*n
    return (1, n-1-t) if t<n else (0, t-n)


def position(x,y,a,b,u,v):
    p,yy = triangles(x-u-1,a)
    q,zz = triangles(y-v-1,b)
    return (p^q, a-1-yy, b-1-zz)


def shell(dims):
    for i in range(3):
        j,k = (i+1)%3,(i+2)%3
        for h in (0,dims[i]):
            for r in range(dims[j]):
                for s in range(dims[k]):
                    v = [0]*3
                    v[i],v[j],v[k] = h,r,s
                    yield i,tuple(v)


def tile(p):
    # p lists the four images in boundary order.
    z, a, b, c = p
    check(add(z,b)==add(a,c), "non-affine")
    check(all(sum(abs(x-y) for x,y in zip(z,v))==1 for v in (a,c)),
          "edge has wrong length")
    check(len(set(p))==4, "collapsed square")
    i, = [i for i in range(3) if z[i]==a[i]==c[i]]
    return i,tuple(map(min,zip(*p)))


def replay(data, count, k, dump=None, *, mirror=False):
    parts = data["pieces"]
    check(not mirror or count==2, "mirror comparison requires two pieces")
    check(len(parts)==count>0 and len(data["charts"])>=k>0, "unexpected counts")
    union=set()
    allcells=[]
    for part in parts:
        check(all(len(p)==2 and all(type(i)==int for i in p) for p in part),
              "non-lattice input")
        cells = [tuple(p) for p in part]
        check(len(set(cells))==len(cells),"duplicate cell")
        polygon(cells)
        faces=[]
        for x,y in cells:
            faces.append(((x,y),(x+1,y),(x+1,y+1),(x,y+1)))
        corners={p for f in faces for p in f}
        check(union.isdisjoint(corners), "pieces touch")
        union.update(corners)
        allcells.extend(faces)
    if len(parts)==2:
        def normal(part):
            x,y=min(part)
            return {(i-x,j-y) for i,j in part}
        if mirror:
            reflected = [(y,x) for x,y in parts[0]]
            check(normal(reflected)==normal(parts[1]), "wrong reflection across the diagonal")
        else:
            check(normal(parts[0])==normal(parts[1]),"pieces are not translates")
    distinct=set()
    seeds=[]
    for row in data["charts"]:
        check(len(row)==4 and all(type(i)==int for i in row), "nonintegral chart")
        a,b,u,v=row
        dims=(1,a-1,b-1)
        check(min(dims)>0 and 2*(a*b-1)==len(allcells), "invalid solid")
        shape=tuple(sorted(dims))
        check(shape not in distinct,"duplicate box")
        distinct.add(shape)
        # Caching each vertex once enforces agreement at all paper edges.
        image={p:position(*p,a,b,u,v) for p in union}
        unused=set(shell(dims))
        for f in allcells:
            t=tile(tuple(image[p] for p in f))
            check(t in unused, f"overlap or off surface at {f[0]}")
            unused.remove(t)
        check(not unused,"uncovered face")
        seeds.append([dims,[[image[x,y],image[x+1,y],image[x,y+1]]
                           for (x,y),*_ in parts]])
    if dump:
        with open(dump,'x',encoding='ascii') as out:
            json.dump({"pieces":parts, "targets":seeds},out,separators=(',',':'))
            out.write('\n')
    return len(allcells), len(distinct)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('file')
    parser.add_argument('--pieces',type=int,default=1)
    parser.add_argument('--minimum',type=int,default=1)
    parser.add_argument('--seeds')
    parser.add_argument('--mirror',action='store_true',
                        help='compare two pieces after reflecting the first across y=x')
    args=parser.parse_args()
    with open(args.file,encoding='ascii') as f:
        a,b=replay(json.load(f),args.pieces,args.minimum,args.seeds,mirror=args.mirror)
    print(f"Physical replay accepted {a*b:,} squares on {b} boxes.")
