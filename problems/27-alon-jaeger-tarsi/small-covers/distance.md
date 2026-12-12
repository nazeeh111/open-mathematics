# A nowhere-zero point in dimension fifteen

**Theorem (11 December 2026).** Over F₅ the one-extra-form theorem holds through rank twelve, and every invertible matrix of order at most fifteen has a nowhere-zero input with nowhere-zero image.

Use the [order-fourteen theorem](../dimension14/README.md), the [order-fifteen reduction](../dimension15/README.md) and the [compressed-cover reductions](ten_cover.md) through the section on supports of overlapping five-circuits. A failure of the matrix statement gives a failure of the one-extra-form theorem in rank at most twelve. A first such failure must be in rank eleven or twelve and forces a list of rank 3 ≤ m ≤ 10 with 2m+2 nonzero labels blocking every functional, with every proper flat containing at most twice its rank in labels. Choose a least rank among **all** such lists. The cited reductions give m = 9 or 10, evaluation distance at least seven, dependency distance at least five, slack at least two in every proper subspace of rank at least two, no six labels in rank four and no eight in rank five. We use no rank-nine exclusion as input.

## A seventh-weight direction would give a smaller cover

Suppose v evaluates nontrivially on exactly seven labels. Normalize these to take value one. Write T for their sum. Some triple a,b,c has affine plane missing T/2, since the four face planes of four affinely independent active labels have empty common intersection. Put H = ker v and D = span(a−b,b−c). No inactive label lies in D by girth. In H/D take all inactive labels and also the image of h = T−a−b. This lies in H and is nonzero modulo D by the plane choice.

This new list still blocks. Indeed a witness lifts to a functional and its shifts along v. The triple now has just one common value. Counting it once leaves five active values summing to the nonzero evaluation of h. They cannot be the five field elements, whose sum is zero. A shift avoids zero everywhere.

The new ambient dimension is m−3 and its length is 2(m−3)+2. Every subspace has surplus at most two. For a preimage F in H containing D, with F strictly smaller than H, adjoining a adds one dimension and at least three labels, so the slack of F is at least three. Passing to F/D increases surplus by four and adding h by at most one. The whole space has surplus two, so the list spans. No subspace of rank one or two attains two. Otherwise F contains at least three or five inactive labels respectively and F + span(a) contains at least six in rank four or eight in rank five.

Choose a minimum-rank flat attaining surplus two. Its outside list modulo the flat is two-arboric by maximality, so a local solution would extend by ordinary affine gluing. Inside the flat every proper subspace has surplus at most one. If equality occurs, the local list and the remaining quotient each have maximum surplus at most one. Solve the former and homogenize the latter with the scaling parameter included in both independent lists, as in the surplus-one gluing proof in [the reductions](ten_cover.md). This uses the one-extra-form theorem only through rank m−3 ≤ 7. Thus our flat itself is a blocking list with every proper flat two-arboric and rank between three and m−3, contradicting minimality.

## Distance eight and simultaneous local extensions

Let C be the evaluation code and B its dual. Write Kᵢ(a;n) for the coefficient of zⁱ in (1−z)ᵃ(1+4z)ⁿ⁻ᵃ. For n=2m+2 use ordinary counts W,V of C,B with W₀=V₀=1 and distances eight and five. Subtract integer multiples of ∑ₐ Kᵢ(a;n)Wₐ − 5ᵐVᵢ = 0 from a scaled target and minimize each residual separately over its interval from zero to code size, fixing the known cells. The [checker](check_distance.py) gives these lower numerators with denominator 10³².

| Rank | Target | Lower numerator |
|---|---|---|
| 9 | W₂₀ | 605528402734454517009521479532937216 |
| 10 with W₂₂=0 | V₅ | 65160095515118439691352662681780224 |

Rank nine is impossible. Rank ten needs at least 163 five-circuits, since V₅ exceeds 648 and each support contributes four nonzero multiples. Their 1630 or more triple incidences exceed the 1540 triples on 22 labels. No two share four by the six-label exclusion. By the [overlap classification](ten_cover.md#the-supports-of-overlapping-five-circuits), the seven positions of a pair sharing three span rank five, contain every label in that span and support a two-dimensional relation code L with column multiplicities 2,2,2,1. Normalize its doubled directions to the coordinate axes and (1,1), and the singleton to (1,s), s=2,3,4, using row operations and coordinate scalings.

Use split counts W[a,b] on these seven and the other fifteen positions. C projects locally to L-perp, with multiplicity 5⁵. B projects onto the entire local space with multiplicity 5⁵ because C has no nonzero word supported on seven positions. For each outside word in the projection of B the local extensions form a whole coset of L. Count such outside words of weight j by their local coset histogram h, using variables N[j,h]. Each is at most 5¹⁰ since the projection has dimension 12−2. At j=0 only L occurs, once, with histogram H=(1,0,0,0,0,12,4,8). Weight j=1 cannot occur by flatness. At j≥2 the least occupied index of h is at least 5−j. The checker enumerates all cosets at each slope by zeroing one entry in each axis pair.

In lexicographic order of (i,j), use the split MacWilliams rows
$$
\sum_{a,b} K_i(a;7)K_j(b;15) W[a,b] - 5^{10}\sum_h h_i N[j,h]=0.
$$
Append the eight local primal margins with right sides $5^3\sum_a H_a K_i(a;7)$ by transforming L, the eight dual margins $\sum_{j,h}h_i N[j,h]=5^5\binom7i4^i$, then N[0,H]=1. Apply the same residual test to W[7,15] with W[0,0]=1 and weights one through seven excluded. The N[0,H] equality enters with its multiplier, and its residual uses the same interval [0,5¹⁰] as every other N variable. At scale 10³⁵ the lower numerator is 235265250854102736018135680650946155762. This is positive, contradicting coverage and proving both assertions.

Run `python3 check_distance.py` here with Python 3.11 or newer. The three multiplier lists are [rank nine](bound9.json), [rank ten](bound10.json) and [local split](split10-7.json). No solver is required for verification.
