# Ribbon-disk search for 19nh_000055346

A smooth disk for this knot would give a smooth Möbius band for 11n36.
The [combinatorial identification](../census/move_check.py) starts at the
band on 11n36 and the Dunfield–Gong diagram, constructs their ideal knot
complements, and replays five and seven legal 4–4 moves respectively.
Both reach the same isomorphism signature. Gordon and Luecke's complement
theorem therefore identifies the knots up to mirror. This conclusion uses
no hyperbolic shapes. Reflection preserves smooth sliceness.
[Gordon and Luecke](https://doi.org/10.1090/S0273-0979-1989-15706-6)

## One oriented saddle, all framings

Regina's `rewrite(0,1,…)` starting at the census diagram gives ten
distinct diagram signatures up to the symmetries of `Link.sig()`. All
have 19 crossings. These are the diagrams reached by Reidemeister moves
without ever exceeding the starting crossing number. For each signature
we take the canonical diagram and try each face-simple band core between
distinct strands, crossing at most one other original strand. At the
crossed strand we allow either over/under choice. Of the two parities of
the half-twist count, only one splits the knot into two components.

Fix the core and its over/under choice. Write its half-twist count as
$p+2n$ for the splitting parity $p$. A full twist adds two mixed
crossings of the same sign between the two new components. Thus their
linking number, with consistent orientations, is affine in $n$ with
slope $+1$ or $-1$. In absolute value it is $|a+n|$; the two values at
$n=0,1$ fix $a$ uniquely. Only $n=-a$ can give the two-component unlink.
The program builds that diagram and checks its linking number directly.

**All 7,626 families miss the two-component unlink at every integer
framing.** In every linking-zero case the Jones polynomial differs from
Regina's polynomial $-x-x^{-1}$ for the unlink. The same checker detects
four successful choices on the stevedore control and simplifies them to
two crossing-free circles. [Checker](level_framings.py) · [Counts and signatures](level-results.txt)

## Which first saddles can admit two disjoint disks?

If a splitting saddle starts a ribbon reduction, the two-component link
at that level must bound two disjoint disks: deleting the band from the
disk separates it into two disks. The following obstruction also applies
to locally flat disjoint disks without a ribbon hypothesis.

Let $W$ be the two-disk exterior and $M$ the boundary link exterior. Give
each meridian its own variable and take coefficients in
$F=\mathbb Q(x,y)$. By relative Alexander duality the ordinary rational
homology of $W$ is that of a wedge of two circles. Twisted boundary
matrix ranks over $F$ are at least the ranks after evaluating $x=y=1$,
so $H_2(W;F)=H_3(W;F)=0$. The meridian action makes $H_0(W;F)=0$.
Since $\chi(W)=-1$, the first homology has dimension one. The additional
pieces of $\partial W$ are $D^2\times S^1$, glued along tori; these
pieces and tori are acyclic over $F$ by their meridian circle factors.
Thus $H_1(M;F)=H_1(\partial W;F)$ under inclusion. Twisted duality
gives $H_1(W,\partial W;F)=0$, so $H_1(M;F)$ surjects onto $H_1(W;F)$.
In particular its dimension is at least one.

The Wirtinger presentation gives a Fox matrix whose rank computes this
dimension as the number of generators minus one minus matrix rank.
If an integer Laurent minor is nonzero at even one finite-field
specialization, it is nonzero over $F$. We test $(x,y)=(2,3)$ modulo 101
and $(5,7)$ modulo 103. A specialization with nullity zero obstructs two
disjoint disks. Positive nullity at these points does not prove sliceness
or even positive generic nullity. [Fox calculation](split_links.py) ·
[Results](split-results.jsonl)

Of the 7,626 linking-zero first saddles, this rank test obstructs 6,285.
In 760 more the checker removes a crossing-free unknot by Reidemeister
moves and verifies the other component's diagram signature against the
original 19-crossing signature. Such a move cannot start a ribbon
presentation with the fewest possible saddles: the disk for the surviving
copy would already have fewer saddles. Among the remaining 581 records,
Fox–Milnor factorization, signature or knot Floer invariants of an
individual component obstruct a further 66. This leaves 515 records
represented by 177 simplified two-component diagram signatures.
[Component tests](component_caps.py) · [Survivors](component-results.jsonl)

## Disks in branched covers

Suppose the link bounds two disjoint disks in a smooth
$\mathbb Z_{(2)}$-homology ball. Branch over either disk. Its branched
double cover is again a $\mathbb Z_{(2)}$-homology ball, and the
other disk has two disjoint lifts. Retain just one of those lifts, then
branch again over it. The resulting closed boundary must bound a rational
homology ball, so its first homology has square order by duality. These
statements also hold for locally flat disks in the topological category.
[Cha–Kim, Theorem 2.2](https://msp.org/gt/2008/12-4/gt-v12-n4-p08-s.pdf)

The checker starts with the two link meridians marked by order-two
orbifold fillings. The two cyclic double covers with three cusps each
lift one marked filling to a primitive filling; the other component
has two order-two lifts. It discards one of the latter by dividing its
meridional filling by two, then takes the double cover branched at the
last marked cusp. All filling coefficients in the last cover are
primitive. It computes the integral first-homology order in both branch
orders. [Cover construction](covering_disks.py) · [Exact orders](covering-results.jsonl)

A nonsquare order, one of 15, 17, 33 or 57, excludes 494 of the 515
records. **Just 21 nontrivial first-band records remain after the
homology and component tests.** All 21 have covering orders 1 in both
directions. One gives a two-component link with both components unknotted.
For that case there is a further smooth obstruction.

Both branch components in this exceptional link are unknots by a
Reidemeister reduction, so the ambient branched cover in either direction
is $S^3$. In one direction the covering knot has $|\tau|=1$. To identify
the knot, the checker rebuilds the cover, fills one lifted meridian and
retains the other cusp. Legal changes of ideal triangulation connect its
exterior to that of the supplied 26-crossing PD. The two paths have 37
and 29 moves. The knot-complement theorem identifies the knot up to
mirror, sufficient for checking $|\tau|$. Knot Floer homology on the PD
then gives the stated absolute value. A knot in $S^3$ bounding a smooth
disk in a rational homology ball has $\tau=0$. This rules out simultaneous
*smooth* disks for that first-band record. [Covering-knot checker](lift_tau.py)
· [Lift diagram](lift-pd.json) · [Triangulation paths](lift-moves.json) ·
[Ozsváth–Szabó, Theorem 1.1](https://arxiv.org/abs/math/0301149)

The remaining 20 first-band records have an unknot component and a
component isotopic up to mirror to Kinoshita–Terasaka. The [component checker](remaining_components.py) reduces all 17 distinct nontrivial component diagrams by Reidemeister moves, first to a common 12-crossing diagram and then to the diagram signature of K11n42. Both knot types are ribbon;
the open requirement in this construction is disjointness of the two
disks. The [KT–unknot search](kt_pair/) tests both a band to a three-component
unlink and a band giving a split union of Kinoshita–Terasaka with two
unknots. Either would supply the required disjoint disks. Both endpoints
were recovered on positive controls; neither occurred in the target runs.
SnapPy numerically matches the twenty meridionally marked exteriors.
Twists along the unknot give a further homology-ball sliceness test.
The six slopes tested have vanishing knot Floer $\tau$ and the Seifert
matrix argument gives Alexander polynomial one for every integer twist.
[Twist calculation and scope](twist_pair/)

## Second saddles

On the 177 retained diagram representatives we also tested every
same-component face band with any integer framing. Linking with the
untouched component is unchanged by twisting; if it vanishes for each
new component, linking of the two new components fixes the only possible
framing, as above. Among 16,735 families there were 8,558 pairwise
linking-zero choices. Every one has Jones polynomial different from the
three-component unlink. These second-saddle tests only concern the
indicated representatives and face bands. [Checker](second_framings.py)
· [Counts](second-results.jsonl)

## Replay

Use [the pinned packages](../bands/requirements.txt). In this directory
run `python level_framings.py`, then `python split_links.py`. The latter
prints the contents of `split-results.jsonl`. With this file present,
`python component_caps.py` produces `component-results.jsonl`. Use that
file with `python covering_disks.py` and `python second_framings.py`.
Run `python lift_tau.py` for the explicit exceptional covering knot.
Diagram simplification can depend on the runtime's ordering decisions;
the archived signatures and PDs pin the actual geometrical inputs.
