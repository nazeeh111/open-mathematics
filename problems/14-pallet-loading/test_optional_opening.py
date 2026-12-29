"""Regression checks for unselected openings, captions and boundary shifts."""
from wide_masks import Mask, solve, parameters, verify
from separated_masks import separated, shape
from test_wide_masks import literal, sweep, make


def check():
    for width in (6,120000,6*2**256):
        for shift in (-4,0,1,3,15):
            h = shift
            M = Mask((-width,0,width),(((h,h+2),),((h+1,h+3),)))
            assert parameters(M,2,3)[2]==(0,)
            assert literal(M,2,3)
            grids = solve(M,2,3,try_short=True)
            assert grids is not None
            sweep(M,2,3,grids)
            assert not any(x<0<x+W for x,y,W,H,w,t in grids)
            assert verify(M,2,3,grids)
            assert not verify(M,2,3,grids+grids[:1])
    print("Reviewer example without a selected span passed 15 cases")
    for dx in (0,120000):
        X = 15+dx
        for y,yes in ((2,True),(4,False)):
            M = make([X,X],(((0,7),),((y,y+7),)))
            assert literal(M,2,5)==yes
            if dx:
                grids = solve(M,2,5)
                assert (grids is not None)==yes
                if grids:
                    sweep(M,2,5,grids)
    print("First figure passed 4 decisions")
    for D in (120000,6*2**120):
        M = make([D+2,D+1,D+2,D+2],(((0,9),),((0,2),(5,9)),((0,3),(6,9)),((0,9),)))
        grids = solve(M,2,3)
        assert literal(M,2,3)
        sweep(M,2,3,grids)
        assert parameters(M,2,3)[0]==19
        holes = ((D,2,D+3,1),(3*D+3,3,D+2,1))
        W,H = 5*D+5,7
        M = shape(W,H,holes)
        assert literal(M,2,3)
        grids = separated(W,H,2,3,holes)
        sweep(M,2,3,grids)
    print("Bent opening and two-hole example passed at two scales")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check()
