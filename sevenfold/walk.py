"""Replay using only the cell lists, side lengths and three corners per piece.

All positions below are ordinary integral vertices. No folding formula, modular
arithmetic or third-party geometry library is used. The first face commits every
neighboring face because a cuboid surface has two unit squares at every unit edge.
"""
import json
from argparse import ArgumentParser


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def difference(a, b):
    return tuple(x-y for x, y in zip(a, b))


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def negative(v):
    return tuple(-x for x in v)


def planar(parts):
    # Count actual vertices and edges while checking the local link at every vertex.
    # An edge-connected planar manifold has one boundary circle iff V-E+F = 1.
    vertices = set()
    result = []
    for part in parts:
        require(isinstance(part, list) and part, "empty component")
        require(all(len(p)==2 and all(type(t) is int for t in p) for p in part),
                "bad coordinates")
        cells = set(map(tuple,part))
        require(len(cells) == len(part), "duplicate cell")
        points, edges = {}, set()
        for x,y in cells:
            for i, v in enumerate(((x,y),(x+1,y),(x+1,y+1),(x,y+1))):
                points[v] = points.get(v,0) | (1<<i)
            edges.update(((x,y,0),(x,y,1),(x+1,y,1),(x,y+1,0)))
        require(not {5,10}.intersection(points.values()), "pinched vertex")
        require(len(points) - len(edges) + len(cells) == 1, "wrong Euler characteristic")
        require(vertices.isdisjoint(points), "components meet")
        vertices.update(points)
        result.append((cells,tuple(part[0]),4*len(cells)-len(edges)))
    return result


def move(p, along, across, sign, bound):
    """Advance one square along a paper axis. The other tangent stays fixed."""
    step = along if sign==1 else negative(along)
    start = add(p,along) if sign==1 else p
    end = add(start,step)
    if any(x<0 or x>n for x,n in zip(end,bound)):
        axis, = (i for i in range(3) if along[i]==across[i]==0)
        inward = 1 if p[axis]==0 else -1
        step = tuple(inward if i==axis else 0 for i in range(3))
        end = add(start,step)
    return (start,step) if sign==1 else (end,negative(step))


def propagate(part, seed, bound, used):
    cells, root, _ = part
    require(len(seed)==3 and all(len(z)==3 and all(type(i) is int for i in z)
                                 for z in seed), "bad seed")
    p, q, r = map(tuple,seed)
    u, v = difference(q,p), difference(r,p)
    require(sum(abs(t) for t in u)==sum(abs(t) for t in v)==1 and
            sum(a*b for a,b in zip(u,v))==0, "seed is not a square")
    todo = [root]
    assigned = {root:(p,u,v)}
    while todo:
        x,y = todo.pop()
        p,u,v = assigned[x,y]
        opposite = add(add(p,u),v)
        center = add(p,opposite)
        axis, = (j for j in range(3) if u[j]==v[j]==0)
        require(p[axis] in (0,bound[axis]) and
                all(0<=h<=n and 0<=t<=n for h,t,n in zip(p,opposite,bound)),
                "face outside solid")
        require(center not in used, "two cells cover the same square")
        used.add(center)
        for i,j in ((1,0),(-1,0),(0,1),(0,-1)):
            nb = x+i,y+j
            if nb not in cells:
                continue
            if i:
                a,b=move(p,u,v,i,bound)
                frame=(a,b,v)
            else:
                a,b=move(p,v,u,j,bound)
                frame=(a,u,b)
            if nb in assigned:
                require(assigned[nb]==frame, "inconsistent common edge")
            else:
                assigned[nb]=frame
                todo.append(nb)
    require(len(assigned)==len(cells), "disconnected component")
    return assigned


def check(doc, num_pieces=1, minimum=1):
    require(set(doc)=={"pieces","targets"}, "unexpected fields")
    require(len(doc["pieces"])==num_pieces>0, "wrong number of components")
    require(len(doc["targets"])>=minimum>0, "too few boxes")
    parts=planar(doc["pieces"])
    n=sum(len(c) for c,_,_ in parts)
    shapes=set()
    for dims,seeds in doc["targets"]:
        require(len(dims)==3 and all(type(t) is int and t>0 for t in dims),
                "dimensions must be positive integers")
        require(len(seeds)==num_pieces, "one seed per component required")
        shape=tuple(sorted(dims))
        require(shape not in shapes, "congruent targets")
        shapes.add(shape)
        a,b,c=dims
        require(n==2*(a*b+b*c+c*a), "area mismatch")
        used=set()
        for part,seed in zip(parts,seeds):
            propagate(part,seed,dims,used)
        require(len(used)==n, "incomplete surface")
    return n, sum(p[2] for p in parts), sorted(shapes)


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('file')
    parser.add_argument('--pieces',type=int,default=1)
    parser.add_argument('--minimum',type=int,default=1)
    args=parser.parse_args()
    with open(args.file,encoding='ascii') as f:
        n,e,d=check(json.load(f),args.pieces,args.minimum)
    print(f"Reconstructed {len(d)} cuboids, checking {n:,} cells and {e:,} joins each.")
