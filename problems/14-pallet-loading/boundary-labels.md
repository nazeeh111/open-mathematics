# Boundary labels for rectangular tilings

[Illustrated paper](boundary-labels.pdf) · [TeX](boundary-labels.tex) · [Source bundle](boundary-labels-arxiv.tar.gz) · [Papers by topic](PAPERS.md)

How much does the interior hole complicate tiling? The [one-hole theorem](boundary-labels.pdf) needs at most a quadratic number of labeled completion tests in the tile count. The input is an explicit list of cells. On a full rectangular board the paper also identifies a sharp threshold for interleaving the two orientations in a single column.

The programs require Python 3.10 or newer with its standard library. [The disk solver](stair_reader.py) supplies common routines. Download the [complete reader archive](boundary-labels-readers.tar.gz) to work independently of the repository.

## One rectangular hole

The common entry point is flat_hole.one_rectangle(cells,a,b,hole). Cells are integer pairs giving the lower left corners of occupied unit squares. The tuple hole=(x,y,r,s) gives its lower left corner, width and height. Remove the hole from a disk with a complete one-cell collar including the corners. The promise is 2≤a<b, coprime, with a=2 or b dividing r or s. Success returns a list of (x,y,width,height) rectangles. A negative instance returns None. Out-of-scope parameters are rejected.

~~~python
from flat_hole import one_rectangle

def grid(x,y,r,s):
    return {(i,j) for i in range(x,x+r) for j in range(y,y+s)}

for a,b,W,H,hole in [
    (2,5,13,11,(5,5,3,1)),
    (3,4,8,10,(3,3,2,4)),
    (2,3,9,9,(2,2,3,3)),
]:
    region=grid(0,0,W,H)-grid(*hole)
    answer=one_rectangle(region,a,b,hole)
    assert answer is not None
    for x,y,w,h in answer:
        covered=grid(x,y,w,h)
        assert sorted((w,h))==[a,b] and covered<=region
        region-=covered
    assert not region
~~~

In the ordinary-group branch the reader uses the two coordinate orders at outer turns and at most 8N labels, with N the tile count. The inward strip calculations from Section 8 are tested in audit_glue.py. The two-commutator reader winding.one_rectangle handles a=2 with neither side divisible by b, and winding.one_hole takes a missing unit cell.

## Prescribed labels

* A word is a tuple of (axis,residue) pairs, axis 0 for horizontal and 1 for vertical. Use residues 1 through d−1 with alternating axes. The identity is ().
* The pair labels=(fa,fb) consists of dictionaries covering exactly all boundary vertices, including corner contacts. For a unit edge (p,q) a transport dictionary assigns its integer on the eastward or northward orientation. Unlisted entries are zero. The opposite orientation uses the negative. Each sum around an occupied cell must vanish.
* labeled.solve(cells,a,b,labels,twist=None) uses the ordinary larger labels. Use twist=labeled.Twist(a,Q,coefficients) for the smaller group.
* winding.solve(cells,b,labels,transport=None,frame=core.Frame()) uses sizes 2 and b. Set transport=(c2,cb). The frame sets the odd steps u,v of the larger commutator, defaulting to 1,1. The smaller steps are always 1,1. The residual difference constraints are in core.py.

## Marked rows and columns

* interfaces.Line(axis,t,low,high,A,B) describes a maximal occupied interval in column t if axis=0 and row t if axis=1. The interval of unit cells is [low,high). A and B are tuples, with A recording offsets as absolute phases modulo b for height a in the reading direction, B modulo a for height b. On a row exchange the two coordinate axes before reading. These are raw lists.
* interfaces.solve(cells,a,b,lines,guesses=None,labels=None,twist=None,commutators=None,frame=...) constructs a simultaneous completion. Without supplied labels use a disk. With labels use twist as above, or commutators=(c2,cb) and optionally a frame. The default search over ranks can be exponential. With one pair of nondecreasing rank tuples per requested interval the verifier is polynomial. interfaces.certificate(line,a,b,shuffle) extracts these ranks from an order such as "AAABB".
* interfaces.raw(tiles,a,b,axis,t,low,high) returns the Line and shuffle. interfaces.capped(cells,a,b,line) uses the disk and right-edge promise of Section 4, with one open interval on the last column and all other edges closed. Tiles may extend past the open edge.
* thin_columns.construct(W,H,a,b,t,A,B,order=None) returns a tiling of the rectangle for H<2ab with the desired order when feasible. thin_columns.two_sides(W,a,b,t,A,B) performs the arithmetic tests assuming valid coordinates, phases and total height.

## Reproduction

Run the tests directly in the problem directory.

~~~sh
python3 -B audit_flat.py
python3 -B audit_rectangle.py
python3 -B audit_core.py
python3 -B audit_residual.py
python3 -B audit_interfaces.py
python3 -B verify_sides.py
python3 -B audit_labeled.py
python3 -B audit_thin.py
python3 -B audit_glue.py
~~~

Alternatively, extract the reader archive in an empty directory and run `bash replay.sh` there. The standalone bundle calls [thin_columns.py](thin_columns.py) `thin.py` and adjusts the corresponding import in [audit_thin.py](audit_thin.py). Its checksum check uses `shasum`. All the tests use explicit areas and some are expensive.

The tests compare independent exact covers, independently propagated contour labels, geometric coverage, bounded conjugacy problems, marked tile ranks, simultaneous rows and columns, one-sided overhangs, and shortest-interval pruning. They include generated families of positive inputs as well as small yes/no tests. They do not establish the theorem. The proofs and the scope of each claim are in the manuscript.
