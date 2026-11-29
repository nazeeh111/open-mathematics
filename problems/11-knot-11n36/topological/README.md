# Locally flat genus one

On Spherogram 2.4.1's normalized diagram for `K11n36`, use
`Band([(6,1),(10,0),(10,1)], [False], -1)`. The band joins two distinct
strands, passes across one strand and has one negative half-twist in
Spherogram's convention. The output is a single knot. The replay gives its
full planar diagram and fixes the chirality and strand numbering.

The determinant of a reduced Wirtinger Alexander matrix of the target is
$t^7$. Thus its Alexander polynomial is 1 up to multiplication by a unit.
The script labels each overpassing Wirtinger arc between successive underpasses,
forms the linear relation at each crossing, deletes the last row and column,
and expands that minor over the integers. The opposite convention for positive
crossings replaces $t$ by its inverse up to a unit. Regina independently
computes the normalized polynomial directly from the PD.

By Freedman's Alexander-polynomial-one disk theorem, the target bounds a
locally flat disk in the four-ball. Attach the band trace in a boundary
collar and cap its inner boundary with this disk. The result is connected,
properly locally flat, has one boundary component and Euler characteristic
zero. Classification of compact surfaces identifies it as a Möbius band.
Moreover $11n36$ has determinant 67. A locally flat slice knot has square
determinant by the Fox–Milnor condition. Therefore the locally flat
nonorientable four-genus is exactly one, including in the convention that
assigns zero to slice knots. Reflection gives the same result for the mirror.

The disk theorem supplies no smooth cap. Regina also identifies the target up to mirror by a search through diagrams related by Reidemeister moves. Its diagram signature reaches that of the Conway knot; Piccirillo proved that knot is not smoothly
slice. The locally flat argument above only uses the explicitly checked
Alexander polynomial. Smooth sliceness of another band target remains a
separate question.

Run `python check.py` with spherogram 2.4.1 and regina 7.4.1. The separate
Lean computation in [Alexander.lean](../lean/Alexander.lean) starts at the
displayed PD. For the disk theorem and smooth obstruction see
[Freedman, The topology of four-dimensional manifolds](https://doi.org/10.4310/jdg/1214437136)
and [Piccirillo, The Conway knot is not slice](https://arxiv.org/abs/1808.02923).


## Prior computation

Lee’s archived search for `11n_36` already lists a band target with
Alexander coefficients `[1]`. The group is labelled `1|[1]|11.219118`.
Thus the existence argument by Freedman's theorem can also be read off
from those earlier data. Here the explicit Spherogram band, kernel-checked
minor and Reidemeister identification supply a separate replay.
[Lee’s archived target groups, commit cb93840](https://github.com/Pinocchio315/linking-forms-nonorientable-genus/blob/cb93840dac74c43be72763978295a88c88941647/data/mobius_J_search.groups.json.gz)

## Exterior of the locally flat band

Choose the Alexander-one disk with infinite cyclic exterior group, generated
by a meridian. Moving outwards across the surface saddle adds a 2-handle to
the disk exterior (turn the local saddle picture into a handle on the
complement). Consequently the Möbius-band exterior group is a quotient of
this cyclic group. Its abelianization is $\mathbb Z/2$: relative Alexander
duality identifies the first homology of the exterior with
$H^2(F,\partial F;\mathbb Z)$, where $F$ is the Möbius band. Equivalently,
a loop reversing orientation on $F$ identifies the meridian with its
inverse, and mod-two linking detects the meridian. Hence this particular
locally flat construction has exterior group $\mathbb Z/2$. [Freedman–Quinn, Theorem 11.7B](https://archive.mpim-bonn.mpg.de/id/eprint/4789/1/FreedmanQuinn-TopologyOf4Manifolds-PMS39.pdf)
