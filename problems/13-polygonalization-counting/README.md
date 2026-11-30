# 13 · Counting simple polygonalizations

**Partial research record, 29 November 2026.** The exact polynomial-time question remains open in the sources checked. This investigation establishes neither a polynomial-time algorithm nor a hardness reduction.

## Fixed-parameter counting

There are exact algorithms with bit running time $2^{O((k+1)\log(k+2))}L^{O(1)}$, where $L$ is the input length and $k$ is **either** the number of points off a most populated line **or** the number of strictly interior points. These bounds answer the counting versions of the two parameter questions in Eppstein's concluding remarks. Both parameters can grow linearly on the same input. [Near-line proof](near-line.md) · [Near-hull proof](near-hull.md) · [Eppstein (2024)](https://doi.org/10.1007/s00453-024-01255-y).

Run `python3 -B near_line.py` and `python3 -B near_hull.py` to reproduce the checks. Each script accepts a JSON array of distinct integer coordinate pairs as an input file. The proofs apply to binary rational coordinates by exact scaling. Independent review checked the geometric invariance arguments, including boundary and collinearity cases. Lean verifies the shared endpoint-placement recurrence, including exact enumeration without duplicate embeddings, and reversal normalization. The geometric compression and fixed-parameter time bounds have written proofs. All three counters also agreed on every one of the 512 subsets of a 3-by-3 integer grid.

## Unrestricted approaches checked on resumption

A two-sided triangulation test counts each general-position polygon once when evaluated on matching boundary orders. Its two interval recursions need the same unknown order; the one-sided version overcounts even after imposing hull order. On a six-point example it gives 44 parses for 24 polygons. The proof identifies exactly where the polynomial algorithm for optional triangular notches uses extra structure. [Two-sided test and verifier](two-sided.md) · [Notch counting](spoke-count.md).

Expanding several hull sites simultaneously yields a leading coefficient accessible through polynomially many ordinary polygon counts. That coefficient counts weighted noncrossing assignments, which the notch algorithm computes in polynomial time independently of the oracle. Interior line clusters give a different weighted sector with obligatory bridges. [Simultaneous expansion](diagonal.md) · [Interior line clusters](line-ports.md).

A reflection recovers a prescribed hull-edge count modulo two; rotational examples show how a fixed polygon can enter the same copy repeatedly. A separate algebraic argument rules out an exact four-terminal planar matchgate for crossing exclusion, even with independent invertible binary basis changes. These restrict specific reductions and local algorithms. [Symmetry proof and tests](symmetry.md) · [Matchgate obstruction](algebraic.md).

## Global cancellation and changes of geometry

A relative Euler-characteristic identity gives unit total weight to each polygon across its compatible convex subdivisions. Explicit evaluation can require exponentially many contributing triangulations. Computing the sum on abstract boundary intervals with only local convexity and emptiness tests gives 172 instead of 140 on eight points. Fixed signed weights on directed ears also fail to normalize deletion. [Euler identity and local test](euler.md) · [Ear certificate](ear-weights.md).

A six-point polygon imposes contradictory cyclic inequalities on the heights in a regular triangulation. A 20-point construction preserves such an obstruction in every affine chart. Even querying every chart on a fixed point set fails a termwise linear prescribed-edge filter, and straight chords in root covers fail to recover the expected winding residues at primes two and three. [Regular-lifting proof](regular.md) · [Projective charts](projective.md) · [Branched covers](cover.md).

Simultaneous inward and outward mutations at marked hull edges realize a Boolean generating polynomial in which every edge pattern can occur. This rules out bounded-order additive formulas. Output-polynomial enumeration independently rules out NP-hard decision reductions that use only polynomially capped answers unless P = NP. [Hull mutations](hull-mutations.md) · [Threshold argument](hardness.md#a-polynomial-baseline-cannot-hide-the-decision-bit).

The pointed pseudotriangulation polytope covers every general-position polygon. Each polygon determines a recognizable labeled face. Two six-point examples have identical face counts in every dimension but 12 and 13 polygonalizations. [Polyhedral characterization and verifier](pseudotriangulation.md).

## Problem and scope

The input is a finite set of distinct points with binary rational coordinates (signed numerator, positive denominator). Labels identify points and impose an arbitrary total order. Count straight-line simple closed polygonal curves using every point exactly once as a listed vertex. Identify rotations and reversals of the vertex list. Keep different edge sets distinct even when the point configuration has a symmetry. Allow straight angles, forbid overlap, backtracking, and intersection of nonincident edges. Return zero for fewer than three points. These conventions include no-three-collinear inputs and assign zero to wholly collinear inputs. Integer coordinates suffice for the same bit-complexity classification on rationals: scale both axes by the product of all denominators, whose bit length is at most their total bit length.

This is the geometric object in [TOPP 16](https://topp.openproblem.net/p16). That statement does not specify a bit model. A polynomial-time upper bound here would answer the binary-rational version. A combinatorial algorithm using polynomially many exact orientation comparisons and polynomial auxiliary work would also apply in the usual real-coordinate comparison setting. A bit-model lower bound would require specifying its reduction and complexity assumption.

## Status check

Searched for simple polygonalizations, polygonizations and non-crossing Hamiltonian cycles in conjunction with exact counting, polynomial time and #P-hardness, including a 2026-specific search. TOPP's current entry labels the question open. Marx and Miltzow give a separator-based subexponential algorithm. Eppstein gives an output-polynomial listing algorithm and explicitly asks about #P-completeness. Listing time polynomial in the number of polygons can be exponential in the input length. No later resolution surfaced in the search. [TOPP and bibliography](https://topp.openproblem.net/p16) · [Marx and Miltzow](https://doi.org/10.4230/LIPIcs.SoCG.2016.52) · [Eppstein](https://doi.org/10.1007/s00453-024-01255-y).

## Exact baseline and upper classification

For n ≥ 3, guess a sequence of n labels in fixed-width binary fields. Reject invalid labels, repetitions, any start other than the least label, and any sequence whose second label exceeds its last. Each unoriented Hamiltonian cycle has exactly one such spelling: rooting fixes rotation, and reversing the cycle interchanges two distinct neighbors. Test each pair of closed segments for intersection, allowing incident pairs to meet exactly at their shared endpoint. Orientation signs and coordinate interval comparisons implement these tests exactly, including collinearity, in polynomial bit time. The valid certificates are therefore in bijection with the requested polygons, proving membership in #P. Exhaustive iteration is an exact factorial-time baseline. The answer has O(n log n) bits by the factorial bound.

## Attempt to aggregate over triangulations

One possible counting scheme sums the Hamiltonian-cycle count of every straight-line triangulation of the input. It counts each cycle once for every triangulation that contains it. On the general-position input (0,0), (6,0), (5,5), (0,4), (2,1), the four simple cycles have support multiplicities 2, 1, 2 and 3 in lexicographic order of canonical representatives. Thus contributions already differ within a single input. A scheme based on a common number of supporting triangulations per cycle fails here. A weighted scheme would still need a way to aggregate the cycle-dependent weights efficiently.

Run `python3 triangulations.py` in this directory to reproduce all four rows. The script independently visits every edge subset and retains maximal crossing-free subsets, precisely the triangulations of this general-position instance. It then enumerates the canonical cycles and tests containment directly.

## Algorithm, hardness and verification

- [Path-state analysis](algorithm.md) gives an exact recurrence and an eight-point example where two prefixes agree on their used vertices, boundary edges and immediate visibility, yet admit different numbers of completions. Run `python3 count.py` to check the witness and `python3 count.py points.json --cross-check` to compare both counters on an integer point set. [Implementation](count.py).
- [Hardness investigation](hardness.md) proves a two-query identity for moving a probe across an edge. At a hull edge it recovers a constrained count on the augmented point set. The worked example shows why this does not immediately implement a prescribed-edge oracle on the original set. Positivity also obstructs parsimonious reductions from #SAT on general-position inputs.
- [Lean 4 verification](lean/README.md) checks reversal normalization for rooted orders, the endpoint-placement recurrence, and parity of the fixed sublist under an involution. The geometry, running time, and reduction arguments are outside that formalization.

Nazeeh Abdul-Hadi selected TOPP 16, specified the required complexity classification and verification standards, and directed preservation of partial work. OpenAI Codex developed the arguments, implemented the checks and prepared this record. No new resolution or claim of priority is made.

The remaining question is whether all completion counts can be aggregated with polynomially many bit operations, or whether an unweighted polygonalization oracle can recover a hard count via a polynomial-time reduction. The examples here exclude specific shortcuts on those two routes.
