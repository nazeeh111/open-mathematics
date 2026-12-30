"""Exact residue and planar checks for a one- or multi-piece certificate."""
import json
import sys


def need(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def topology(piece):
    # For one edge-connected subset of the plane, Euler characteristic one
    # rules out bounded components of its complement. Exclude pinches locally.
    need(len(piece) > 0, "empty piece")
    todo = set(piece)
    need(len(todo) == len(piece), "repeated square")
    stack = [todo.pop()]
    while stack:
        x, y = stack.pop()
        for nb in ((x-1,y),(x+1,y),(x,y-1),(x,y+1)):
            if nb in todo:
                stack.append(nb)
                todo.remove(nb)
    need(not todo, "disconnected piece")
    local = {}
    for x,y in piece:
        for i,(u,v) in enumerate(((x,y),(x+1,y),(x+1,y+1),(x,y+1))):
            local[u,v] = local.get((u,v),0) | (1 << i)
    need(not {5,10}.intersection(local.values()), "diagonal pinch")
    cells = set(piece)
    joins = sum(((x+1,y) in cells) + ((x,y+1) in cells) for x,y in piece)
    need(len(local) - 3*len(cells) + joins == 1, "hole")
    return local.keys(), joins


def verify(doc, pieces=1, minimum=1):
    need(set(doc)=={"pieces","charts"}, "wrong fields")
    need(type(doc["pieces"]) is list and len(doc["pieces"])==pieces, "wrong number of pieces")
    cells, vertices, edges = [], set(), 0
    for p in doc["pieces"]:
        need(all(len(q)==2 and all(type(i) is int for i in q) for q in p), "bad cell")
        part = [tuple(q) for q in p]
        pts, m = topology(part)
        need(vertices.isdisjoint(pts), "pieces touch")
        vertices.update(pts)
        cells.extend(part)
        edges += m
    sizes = set()
    for chart in doc["charts"]:
        need(len(chart)==4 and all(type(i) is int for i in chart), "bad chart")
        a,b,u,v = chart
        need(min(a,b)>=2 and 2*(a*b-1)==len(cells), "wrong box area")
        box = tuple(sorted((1,a-1,b-1)))
        need(box not in sizes, "congruent boxes")
        sizes.add(box)
        occupied = bytearray(4*a*b)
        for x,y in cells:
            i,j = (x-u)%(2*a), (y-v)%(2*b)
            pos = i*2*b+j
            neg = (-i%(2*a))*2*b+(-j%(2*b))
            if pos==neg or occupied[pos]:
                raise ValueError(f"forbidden square or overlap at {(x,y)} on {box}")
            occupied[pos] = occupied[neg] = 1
        need(occupied.count(0)==4, "missing coverage")
    need(len(sizes)>=minimum>0, "too few targets")
    return len(cells), edges, sorted(sizes)


if __name__=="__main__":
    from argparse import ArgumentParser
    p = ArgumentParser(description=__doc__)
    p.add_argument("file")
    p.add_argument("--pieces", type=int, default=1)
    p.add_argument("--minimum", type=int, default=1)
    args = p.parse_args()
    with open(args.file, encoding="ascii") as f:
        count,joins,sizes = verify(json.load(f), args.pieces, args.minimum)
    print(f"{args.pieces} disk(s), {count} squares, {joins} joins, {len(sizes)} boxes", sizes)
