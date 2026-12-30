"""Expand four path templates into a unit-grid boundary and a list of charts."""
import argparse
from collections import defaultdict
import json

def costs(data):
    a,b=data["scale"]
    p,q=data["shift"]
    lengths=[abs(2*a*x+p)+abs(2*b*y+q) for x,y in data["vectors"]]
    perimeter=sum(lengths[ord(c.upper())-65] for c in data["word"])
    m,n,_,_=data["charts"][0]
    return perimeter,2*a*b*m*n-2


def half_path(x, y, higher):
    """Take a shortest grid path, rounding the horizontal position on each diagonal."""
    if x*y <= 0 or x%2 != 1 or y%2 != 1:
        raise ValueError("expected two odd displacements with the same sign")
    horizontal, vertical = ("E","N") if x>0 else ("W","S")
    w, h = abs(x)//2, abs(y)//2
    n = w + h
    p = 0
    path = []
    for i in range(1,n+1):
        t = (i*w + (n-1 if higher else 0))//n
        path.append(horizontal if t>p else vertical)
        p = t
    return "".join(path), horizontal, vertical


def make(data):
    a,b = data["scale"]
    p,q = data["shift"]
    v = [(2*a*x+p,2*b*y+q) for x,y in data["vectors"]]
    if a<1 or b<1 or len(v)!=4:
        raise ValueError("wrong scale or number of paths")
    turns = {}
    for i,(x,y) in enumerate(v):
        (u,w), = [r for j,r in enumerate(v) if i!=j and x*r[0]>0]
        path,h,k = half_path(x,y,x*w>y*u)
        if "paths" in data:
            custom = data["paths"][i]
            if set(custom)-{h,k} or custom.count(h)!=path.count(h) or custom.count(k)!=path.count(k):
                raise ValueError("wrong path displacement")
            path = custom
        turns["ABCD"[i]] = path+k+h+path[::-1]
        turns["abcd"[i]] = path+h+k+path[::-1]
    flip = str.maketrans("EWNS","WESN")
    boundary = "".join(turns[c].translate(flip) if i%2 else turns[c]
                       for i,c in enumerate(data["word"]))
    charts = [(a*m,b*n,a*x+(p-1)//2,b*y+(q-1)//2) for m,n,x,y in data["charts"]]
    return boundary,charts


def cells(boundary):
    rows = defaultdict(list)
    x = y = 0
    for c in boundary:
        if c in "NS":
            rows[y - (c=="S")].append(x)
            y += 1 if c=="N" else -1
        else:
            x += 1 if c=="E" else -1
    if x or y:
        raise ValueError("open outline")
    for y in sorted(rows):
        pts = sorted(rows[y])
        if len(pts)%2:
            raise ValueError("odd intersections")
        for i in range(0,len(pts),2):
            for x in range(pts[i],pts[i+1]):
                yield (x,y)


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file")
    parser.add_argument("--cells", action="store_true",
                        help="emit all paper cells as JSON for the Python checkers")
    parser.add_argument("--size", action="store_true", help="count steps and cells without expanding the outline")
    parser.add_argument("--expand-large", action="store_true", help="allow materializing more than 30 million steps or cells")
    args = parser.parse_args()
    with open(args.file,encoding="ascii") as f:
        data=json.load(f)
    steps,area=costs(data)
    if args.size:
        print(f"{steps:,} unit steps. Expected area {area:,}.")
        raise SystemExit(0)
    if not args.expand_large and max(steps,area if args.cells else 0)>30_000_000:
        parser.error(f"compact description of {steps:,} steps and {area:,} squares. Use --size to inspect it or --expand-large for full expansion.")
    path,targets = make(data)
    if args.cells:
        print(json.dumps({"pieces":[list(cells(path))],"charts":targets},separators=(",",":")))
    else:
        print(path)
        print(len(targets))
        for chart in targets:
            print(*chart)
