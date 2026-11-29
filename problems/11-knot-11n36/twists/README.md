# Screening every framing for an unknotted target

Fix the standard SnapPy diagram of 11n36. Take the face-simple band cores
enumerated in [search.py](../bands/search.py) that cross zero through three
distinct original arcs, use distinct attaching arcs and avoid returning to
an attaching arc. Fix an over/under choice at each crossing of a core.
**No integer framing of any of these 9,432 families gives the unknot.**
This allows arbitrarily many half-twists at the band. Slice targets of
positive crossing number can still give a smooth Möbius band.

Here is the framing calculation. Isolate the band in a ball with four
marked ends. In the double cover of its boundary sphere branched at the four
ends, the untwisted horizontal and vertical rational tangles give primitive
slopes of intersection one. Filling with the straight-through attaching
strands recovers the original knot. Write its slope as $m$. A crosswise
reconnection with $t$ half-twists has slope $l+t m$, after choosing signs
and the zero twist slope $l$. A half-twist interchanging two marked points
lifts to a Dehn twist along $m$. Hence increasing the half-twist count by
two adds $2m$. The exterior double cover has first rational Betti number
one since it has torus boundary and the $m$-filling has finite first
homology. For any filling slope $s$, the order of its finite first homology
is the order of the torsion subgroup of the exterior times the absolute
value of the free coordinate of the image of $s$ in first homology. This
follows by quotienting by the class of $s$. Its value at $m$ is
$\det(11n36)=67$.

Only one parity $p$ of the half-twist count gives a knot. For $t=p+2n$ the
determinant of that knot is therefore $|a+134n|$ for some integer $a$;
the overall sign can be chosen to give the signed determinant coefficient $+134$. The values at
$n=0,1$ determine $a$ uniquely. The script checks both signs of the first
determinant against the second, then solves $a+134n=\pm1$ exactly in
integers. There are 419 such parameter choices counted with multiplicity.
Regina evaluates the normalized Jones polynomial of every one. Each differs
from 1, the value on the unknot.

| Crossed arcs | Families with all framings tested | Determinant-one choices | Nontrivial Jones polynomial |
|---|---:|---:|---:|
| 0 | 60 | 3 | 3 |
| 1 | 312 | 18 | 18 |
| 2 | 1,580 | 82 | 82 |
| 3 | 7,480 | 316 | 316 |

Run `python twists/unknot.py` from the problem folder using its pinned
packages. [Recorded counts and twist distribution](counts.txt)
