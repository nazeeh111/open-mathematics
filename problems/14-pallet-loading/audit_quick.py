"""Short independent panel replay and examples appearing in the manuscript."""
from dataclasses import replace
from types import SimpleNamespace

from cyclic import Array, footprint
from audit_pumping import _CheckOutput
from panel_replay import replay, check_partition
from pumping import PANEL
from pumping_program import Program
from lattice_pairs import basis, StablePair


def audit():
    cases = ((2,3,1,2,1),(3,5,12,5,2),(8,9,33,68,1),(17,18,13,7,2),
             (37,38,3,7,3),(65,66,13,11,4),(9,17,4,19,2))
    total = moved = turns = holes = grids = 0
    for a,b,w,h,l in cases:
        p = a*b
        W = 4000*PANEL*p + w
        H = l*PANEL*p + h
        s = Program(W,H,a,b).finite()
        out = replay(s)
        assert check_partition(s,out.grids,out.holes) == (W*H-s.k)//p
        print("wall residues",w,h,"tile",a,b,"moves",s.count,"grids",len(out.grids),
              "holes",len(out.holes),"panels",s.panels,flush=True)
        grids += len(out.grids)
        holes += len(out.holes)
        total += 1
        moved += s.count
        turns += s.panels[1]-1
    print("physical",total,"turns",turns,"moves",moved,"grids",grids,"holes",holes,flush=True)


def examples():
    z = Array(1,2,4,3,4,3)
    grids = []
    free = {(i,j) for i in range(z.width) for j in range(z.height)}
    for i in range(3):
        for j in range(3):
            p = z.grid_at(i,j,3,4)
            grids.append(p)
            for r in range(p.x,p.x+p.w):
                for t in range(p.y,p.y+p.h):
                    free.remove((r,t))
    assert free == {(7,3),(3,6)}
    holes = sorted((x,y,1,1) for x,y in free)
    plan = SimpleNamespace(a=3,b=4,W=z.width,H=z.height,k=2)

    def corner_check(layout):
        out = _CheckOutput(plan)
        for grid in layout:
            out.grids.append(grid)
        for gap in holes:
            out.holes.append(gap)
        out.verify()

    assert check_partition(plan,grids,holes) == 9
    corner_check(grids)
    trials = 0
    for i,g in enumerate(grids):
        for dx,dy in ((0,1),(0,-1),(1,0),(-1,0)):
            if not 0<=g.x+dx<=plan.W-g.w or not 0<=g.y+dy<=plan.H-g.h:
                continue
            # Same volume, still contained, but no longer a valid partition.
            damaged = grids.copy()
            damaged[i] = replace(g,x=g.x+dx,y=g.y+dy)
            try:
                check_partition(plan,damaged,holes)
            except ArithmeticError as error:
                assert str(error)=="overlap"
            else:
                raise AssertionError("slab sweep accepted shifted grid")
            try:
                corner_check(damaged)
            except AssertionError:
                pass
            else:
                raise AssertionError("corner check accepted shifted grid")
            trials += 1
    assert trials
    print("slab and signed-corner checks rejected in-board shifts",trials,flush=True)
    v = basis(300001,300004,9)
    assert v.d == (3,2) and v.z == (1,100001)
    example = StablePair(v,(1,6),(2,3))
    assert example.next_box == 3
    assert footprint(274285,213031,401,405) == 100
    assert 274285*213031 == 359787*401*405 + 100
    print("examples",free,v.d,v.z,"two paired fillers, 359787 impossible",flush=True)


if __name__ == "__main__":
    examples()
    audit()
