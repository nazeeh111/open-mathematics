# A restriction on all one-band targets

Let $J$ be *any* knot obtained from 11n36 by a single band surgery.
Its branched-double-cover homology $H$ is either cyclic or has invariant
factors $67,67k$ for a positive integer $k$. In particular, a band to
$A\mathbin{\#}(-A)$ is impossible unless $\det(A)$ divides 67.
Here $-A$ is the concordance inverse of $A$. This rules out an entire
family of natural ribbon caps independently of the diagram and framing.

**Proof.** A regular neighborhood of the band is a rational tangle ball
before and after the surgery. The double cover of its exterior, $M$, has
one torus boundary component. The two branched covers are Dehn fillings
of $M$. Since either filling is a rational homology sphere,
$H_1(M;\mathbb Z)=\mathbb Z\oplus T$ with $T$ finite: the free rank
is at most one by the filling presentation and at least one by duality
for a compact orientable manifold with torus boundary. Each filling
kills one element whose free coordinate is nonzero. The torsion subgroup
$T$ therefore injects into each filled homology group and its quotient
there is cyclic. For the source the filled group has order 67, a prime.
Consequently $|T|$ is either 1 or 67.

The target group $H$ is an extension of a cyclic group by $T$. Hence it
has at most two generators. Moreover $|H|/\exp(H)$ divides $|T|$ because
the order of the cyclic quotient $H/T$ divides $\exp(H)$. In invariant
factor form this gives precisely the alternatives stated above. For the
double $A\#(-A)$, the target group is $G\oplus G$ with
$|G|=\det(A)=d$. Its exponent divides $d$, so the same divisibility gives
$d\mid |T|\mid67$. This is a necessary condition. The cases $d=1,67$
include candidates with no known band.

[reverse_doubles.py](reverse_doubles.py) independently screens the
canonical connected-sum diagrams $A\#\overline A$ for the 34 prime
representatives through eight crossings other than $8_{17}$. The
selected knots are invertible. On all 25,917 face-simple families with
zero or one crossed strand, no integer framing has determinant 67. The
script uses the same all-framings identity as the [forward test](../twists/),
now with slope $2\det(A)^2$. [Counts by source](doubles.jsonl)

## Testing a disk for the 19-crossing target

[ribbon_two.py](ribbon_two.py) starts with the published 19-crossing PD
of `19nh_000055346`. It tries two successive *oriented* splitting
saddles, allowing up to three half-twists of either sign and shortest dual
paths crossing at most two strands first and one strand second. The
first stage has 3,120 bands. Of the 708 with linking number zero, 101
pass the determinant screen. If the final three-component link were an
unlink, the intermediate two-component link would bound two disjoint
disks. Its double branched cover would bound a rational homology
$S^1\times B^3$, so its determinant must vanish. This explains that
screen. The final stage tests linking numbers and Reidemeister reductions
to a crossing-free unlink. The retained first bands led to 107,773 second-band trials; 14,262 had all pairwise linking numbers zero. The unlink detector found no disk for the 19-crossing target. It recognizes the stevedore and the connected
sum of two stevedores as controls. [Run record](result.txt)

Failure of the attempted simplifications supplies no obstruction to a
smooth disk. Smooth sliceness of the 19-crossing target is recorded as
unknown in the [census comparison](../census/).

An [all-framing search on ten diagrams](level-search.md) further reduces the possible first saddles for a minimal ribbon presentation of the 19-crossing target.
