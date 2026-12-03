# Cross-slot recombination and parameter limits

Use the trace convention of the [Li–Wang–Hu family](https://arxiv.org/html/2607.15069v2#A1).
Write $V_i$ and $W_j$ for the rational spans of the Laurent coefficient
vectors of the right and third factors of slots $i,j$. A cross-slot product
means a simple matrix $v\otimes w$ with $v\in V_i$, $w\in W_j$, where the
labels may be chosen independently. Its left factor is arbitrary.

**Obstruction.** A 47-product algorithm built from these cross-slot products
would need at least five terms whose paired factors cannot be assigned to a
common slot, and at least two paired matrices outside the 104-dimensional
space $D$ defined below. For a fixed common parameter, even keeping just
the right-factor dictionary forces at least 48 terms regardless of the
choices in the other two modes. The same holds for the trace-output
dictionary. These conditions leave other rational constructions open.

## The 2,304 slot choices

Put $D=\sum_i V_i\otimes W_i$. The [previous computation](README.md) gives
a 56-dimensional subspace $N$ of $D$ and a basis $q_1,\ldots,q_{48}$ of
$D/N$, where $q_i$ is the class of the constant product from slot $i$.
The trace tensor maps to $\sum_i u_i\otimes q_i$ with all $u_i$ nonzero.

For each ordered $(i,j)$ the checker computes $(V_i\otimes W_j)\cap D$ and
its projection into $D/N$ by exact elimination over the rationals. Before
the simple-matrix condition, 2,200 intersections have zero image, 83 use
one coordinate, 17 use two coordinates and four use four coordinates.
The image support of a linear space alone can overstate what a single product
can realize.

Each local factor space has a verified basis of at most two vectors. Write
a paired matrix in the resulting two-by-two coefficient grid, padding
missing rows or columns by zeros. It is a single nonzero product exactly
when its determinant vanishes and the grid is nonzero. On the intersection
basis the checker restricts both this determinant and each candidate
coordinate product $q_s^*q_t^*$ as quadratic polynomials. It computes
diagonal coefficients by evaluation and mixed coefficients by polarization.
Whenever the coordinate product is a scalar multiple of the determinant,
it vanishes on every simple matrix in the intersection.

This leaves exactly two pairs of labels that can occur together: $(2,40)$
and $(27,47)$, numbered from one. Each has a nonzero simple-matrix witness.
These pairs are disjoint, so every admissible paired matrix in $D$ projects
into one of 44 singleton coordinate blocks or two two-dimensional blocks
(or to zero). On each of the two-label blocks the two first factors are
independent. Consequently the target needs at least one term for each
singleton and at least two terms for each two-dimensional block. This
gives $44+2+2=48$ terms whenever all paired matrices are in $D$.

Exactly one paired matrix outside $D$ would give a nonzero tensor after
quotienting by $D$, whereas the target maps to zero. To see the other
requirement, suppose there are $m\le4$ terms outside the common-slot
model in a scheme of length at most 47. Assign a slot to every common-slot
term. At least $m+1$ labels are unassigned. Quotient the paired side by
$N$ and the constant products of the assigned slots. The projected target
has flattening rank equal to the rank of the first forms on the unassigned labels.
For $m\ge1$ this is at least $m$, since every subset of at most five first
forms has nullity at most one by the [circuit test](pair_locus.py).
The family uses the same projective first forms as the archived baseline,
a fact checked slot by slot. With only $m$ remaining terms, equality is
necessary and their projected paired matrices must span exactly the target
slice image. Their preimages therefore lie in $D$. This brings the whole
scheme under the 48-term bound. When $m=0$ that bound already applies.
[Intersection and determinant checker](cross_slots.py) · [Census](cross-slots.txt)

## Six-slot construction search

We also tried a specific way to supply five cross-slot terms. Retain 42
slot labels, allowing every factor within their right and output spans
to vary and every left form to change. Replace the six other slots by
five products, taking either label of each product from those six,
with arbitrary repetitions and arbitrary rational coefficients. Every such
exchange is excluded. Of 4,896 choices of six-set and omitted labels, 86
pools passed the first test. They yielded 40 (six-set, five-block multiset)
instances under the more precise span test. All 40 failed the individual-block rank
test. Since
a scheme with four or fewer exceptions is impossible, all five
assigned pairs must use different right and output labels *within* each
pair. Different terms may use the same pair.

Let $q$ be the rank of the six missing first forms. Quotient by $N$ and the
42 assigned constant products. Rank $q>5$ rules out the exchange directly;
rank $q=5$ forces every exceptional pair into $D$ and gives the preceding
48-term bound. Thus $q\le4$. Modulo three, the six columns must contain two
distinct circuits. The minimal union of two short circuits has size six;
enumeration gives 136 candidate six-sets. Using a finite field only
enlarges this candidate list.

For each set subtract the 42 retained full paired spaces by quotienting.
The 16 target slices must all belong to the span of the five chosen
cross-slot blocks. Five terms can use at most five of the six labels on
each side, so the checker considers all 36 choices of an omitted right
label and an omitted output label. It first tests the span of all permitted
blocks for that choice. For each surviving pool it branches on a nonzero
target coordinate: at least one selected block must supply that coordinate.
It quotients by each such block in turn, excluding earlier branch choices.
Once the targets are covered, the search includes all permitted supersets
and repeated block assignments up to five terms.

For each surviving multiset, omit one distinct block at a time and project
all target slices modulo the other blocks. The projected flattening rank
cannot exceed the multiplicity of the omitted block. This tests a condition
lost when a whole block was allowed at unit cost. For example, with omitted
slots $4,14,21,30,34,42$, a cyclic permutation of $4,14,30$ together with
$(34,21)$ and $(42,34)$ passes the span test. Omitting $(34,21)$ leaves
rank two, whereas its single proposed term supplies at most one.
[Exact search](exchange.py) · [Census](six-slot-exchange.txt)

## One fixed dictionary along the full curve

Fix any nonzero rational parameter $t$. Use the eight disjoint four-slot
blocks from the [baseline certificate](../factor-dictionary.md) in the
selected mode. For each block the checker constructs a polynomial probe
$p(t)$ annihilating the other 44 factors by setting every Laurent coefficient
of each pairing to zero. Three probes have degree zero and five have
degree one in each mode. The gcd of the 16 entries has no nonzero root.
Exact polynomial minor tests verify that all probes have rank at most
one, all 32 covered factors have rank at most one, and all other factors
have rank at most two. For a bound $b$, multiplying entries by $t$ makes
a minor of size $b+1$ a polynomial of degree at most $2(b+1)$, so
$2(b+1)+1$ distinct exact evaluations suffice.

Every probe is thus nonzero of rank one. Contracting matrix multiplication
against it has rank four. Each block must supply at least four terms, even
with repetitions or omissions in the dictionary. The separate permutation
flattening has rank 64, so the sum of the selected-mode matrix ranks is at
least 64. Counting the 32 forced rank-one terms gives $2r\ge64+32=96$.
If any factor is assigned a label in several ways, fixing one assignment
suffices. The annihilation identities hold for every assignment.

At zero and infinity take the projective limits of individual factors
and probes by retaining their first or last nonzero Laurent coefficients.
The active supports can shrink at either endpoint. Orthogonality is preserved: normalize each vector first, then evaluate
the identically zero pairing. Rank caps persist by the same minor identities.
This proves the 48-term lower bound at zero as well. At infinity the
endpoint dictionary spans only 12 dimensions in each tested mode.
The target has flattening rank 16 there, excluding that dictionary at any
term count. These statements concern the limiting factor directions;
the original 48 summands can have poles.

Run `python3 cross_slots.py`, `python3 exchange.py` and `python3 family_probes.py` in this directory.
All three use standard-library exact arithmetic. [Parameter checker](family_probes.py) · [Probe and endpoint results](family-probes.txt)
