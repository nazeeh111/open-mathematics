"""Paired-edge compression control for a four-spoke square."""
from itertools import product
from pilot import accepts_constraints, named_constraints


def witness_tree(boundary, original):
    a,b = boundary
    remaining = sorted(set(range(1,6))-{a,b})
    # Each forbidden spoke color r has a path t,r,t at its terminal.
    edges = []
    next_vertex = 1
    for t, guards in ((a,remaining[:2]),(b,remaining[2:])):
        neighbor = next_vertex
        next_vertex += 1
        edges.append((0,neighbor,t))
        for r in guards:
            edges.extend([(neighbor,next_vertex,r),(next_vertex,next_vertex+1,t)])
            next_vertex += 2
    # A second coloring identifies the two flank palettes on different arms.
    swap = (0,4,2,5,1,3)
    return [(u,v,c if original else swap[c]) for u,v,c in edges]


def make(original):
    rows = []
    for i in range(4):
        tree = witness_tree((1,3) if i%2==0 else (4,5), original or i%2==0)
        rows.extend((10*i+u,10*i+v,c) for u,v,c in tree)
    # Join the four exteriors through distal leaves, with bridge colors chosen below.
    links = [(10*i+3,10*(i+1)+3) for i in range(3)]
    return rows, links


def run():
    rows, links = make(True)
    es = [(u,v) for u,v,_ in rows] + links
    cs = [c for _,_,c in rows]
    terminals = [0,10,20,30]
    caps = [(0,20),(10,30)]
    small = named_constraints(es+caps)
    bridges = next(w for w in product(range(6),repeat=3)
                   if accepts_constraints(small, cs+list(w)+[0,0]))
    spokes = [(x,40+i) for i,x in enumerate(terminals)]
    rim = [(40+i,40+(i+1)%4) for i in range(4)]
    for edge in spokes:
        c = named_constraints(es+[edge])
        assert [p for p in range(6) if accepts_constraints(c,cs+list(bridges)+[p])] == [0]
    target = named_constraints(es+spokes+rim)
    assert not any(accepts_constraints(target,cs+list(bridges)+[0]*4+list(w))
                   for w in product(range(6),repeat=4))
    new_rows,_ = make(False)
    recolored = [c for _,_,c in new_rows]
    assert any(accepts_constraints(target,recolored+list(w)+[0]*4+[2,4,2,5])
               for w in product(range(6),repeat=3))
    print('Connected four-port fixture: all four spokes forced, no fixed-exterior restoration.')
    print('Verified six-color restoration after exterior recoloring.')


if __name__ == '__main__':
    run()
