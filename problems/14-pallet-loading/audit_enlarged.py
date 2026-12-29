"""Actual geometric check of a directed exchange using extra periods.

There is a vertical prefix and a horizontal suffix. Borrowing must cross both.
Each board is checked by a separate slab sweep of the emitted grid rectangles.
"""
from math import gcd
from random import Random
from types import SimpleNamespace

from lattice_pairs import basis, StablePair
from panel_replay import Output, Sweep, check_partition, dims
from pumping_program import Local


def exchange(a, b, z, turned):
    p = a*b
    X, Y = z.width, z.height
    U, V = X - X % p, Y - Y % p
    c, e = X-U, Y-V
    W, H = 4*p+X, 4*p+Y
    assert c*e > 0 and (U or V)
    plan = SimpleNamespace(a=a,b=b,W=W,H=H,k=z.waste)
    out = Output(plan)
    out.turned = turned
    out.rectangle(U,0,4*p+c,2*p)
    out.rectangle(U+2*p+c,2*p,2*p,2*p+e)
    sweep = Sweep(out,0,0,U,V,((1,0),(0,c),(1,e),(0,0)))
    assert dims(sweep.path) == (W,H)
    if U:
        sweep.borrow(3,0,U)
        assert sweep.path[3:5] == [(0,U),(0,2*p+c)]
        sweep.path[3:5] = [(0,2*p+X)]
    if V:
        sweep.borrow(5,1,V)
        assert sweep.path[4:6] == [(1,2*p+e),(1,V)]
        sweep.path[4:6] = [(1,2*p+Y)]
    assert sweep.path[3:5] == [(0,2*p+X),(1,2*p+Y)]
    assert sweep.origin(3) == (0,2*p)
    Local(z).draw(out,*sweep.origin(3))
    sweep.path[3:5] = [(1,V),(1,2*p+e),(0,2*p+c),(0,U)]
    sweep.release(6)
    sweep.release(3)
    assert sweep.path == [(1,V),(0,0),(1,2*p),(1,2*p+e),
                          (0,2*p+c),(0,2*p),(1,0),(0,U)]
    assert dims(sweep.path) == (W,H)
    assert check_partition(plan,out.grids,out.holes) * p + z.waste == W*H
    return len(out.grids), len(out.holes)


def audit():
    rng = Random(313172)
    runs = grids = holes = 0
    axes = [0,0,0,0]
    seen = set()
    for _ in range(128):
        D = rng.randrange(4, 700)
        a = D*30001+1
        b = rng.randrange(a+1, 40*a)
        if gcd(a,b) != 1:
            continue
        base = basis(a,b,D)
        t = StablePair(base, (1,D), (D,1))
        for u,v,z in t.pairs:
            if z is None or max(z.width,z.height) < a*b or z.R+z.T > 100 or z in seen:
                continue
            seen.add(z)
            axes[int(z.width>=a*b)+2*int(z.height>=a*b)] += 1
            for flipped in (True,False):
                g,h = exchange(a,b,z,flipped)
                grids += g
                holes += h
                runs += 1
        if min(axes[1:]) >= 5:
            break
    assert min(axes[1:]) >= 1 and runs
    print("oversize exchange sweeps",runs,"width, height, both before reflection",axes[1:],
          "actual grid boxes",grids,"actual rectangular gaps",holes,flush=True)


if __name__ == '__main__':
    audit()
