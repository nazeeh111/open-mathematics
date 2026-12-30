"""Independent full-height simulations and API boundary checks for wide masks."""
from collections import Counter
from itertools import product

import wide_masks as words
from test_wide_masks import literal, make, sweep
from separated_masks import shape, separated


def both_nontrivial():
    L = 60000
    counts = Counter()
    for x,y,r,h,w in product(range(6),range(2,10),range(6),(1,5),(1,5)):
        H = 13
        if y+h>=H or ((3*L+x+r+w)*H-w*h)%6:
            continue
        M = make((L+x,L+w,L+r),(((0,H),),((0,y),(y+h,H)),((0,H),)))
        plan = words.solve(M,2,3)
        truth = literal(M,2,3)
        assert (plan is not None)==truth
        if plan is not None:
            sweep(M,2,3,plan)
        graph = words._Graph(M)
        for t,m in ((2,3),(3,2)):
            eqn = words._Projection(graph,graph.components[0],t,m)
            assert eqn.U and eqn.V
        counts["cases"] += 1
        counts["yes"] += truth
    assert counts=={"cases":168,"yes":8}
    print("Two nontrivial conjugacy equations",dict(counts),flush=True)


def reject_guards():
    L = 120000
    M = shape(5*L,6,((L,2,L,2),(3*L,2,L,2)))
    short = shape(12,6,((3,2,6,2),))
    pairs = ((L,2,L+1,1),(3*L+1,2,L+1,1))
    seen = 0
    for action,kind in [
        (lambda:words.solve(M,2,3),words.OutsideRange),
        (lambda:words.solve(short,2,3),words.OutsideRange),
        (lambda:separated(5*L+2,7,2,3,pairs),words.OutsideRange),
        (lambda:words.solve(M,6,4),ValueError),
        (lambda:words.solve(M,True,2),ValueError),
        (lambda:words.Mask((0,0),(((0,2),),)),ValueError),
        (lambda:words.Mask((0,1),(((0,2),(2,4)),)),ValueError),
        (lambda:words.Mask((0,1),(((0,2.0),),)),ValueError),
        (lambda:shape(20,20,((0,1,5,5),)),ValueError)]:
        try:
            action()
        except kind:
            seen += 1
        else:
            raise AssertionError(kind)
    assert seen==9
    print("Outside-range and malformed input checks",seen,flush=True)
    cert = separated(5*L,6,2,3,((L,2,L,2),(3*L,2,L,2)))
    assert cert
    sweep(M,2,3,cert)
    assert words.verify(M,2,3,cert)
    for bad in (cert[:-1],cert+cert[:1],((True,0,2,3,2,3),)+cert[1:],
                ((0,0,2,3,1,6),)+cert[1:],((0,0,2,3,2,3),)+cert,
                ((-1,0,2,3,2,3),)+cert[1:],list(cert)):
        assert not words.verify(M,2,3,bad)
    print("Verified separated certificate and rejected 7 malformed plans")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    both_nontrivial()
    reject_guards()
