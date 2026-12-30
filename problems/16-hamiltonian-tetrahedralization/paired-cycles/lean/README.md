# Paired cycles on five and seven rim sites

This directory contains Lean 4.19.0 proofs for a bipyramid with poles
A and B and a cyclically ordered rim. Each rim side has a required
exterior node joining the owners of its two pole faces. A cycle must
visit every cell and every required node once.

The input records the signs of determinants on increasing quadruples of
rim sites. The original binary proof treats nonzero signs. The ternary
proof allows exact zeros, subject to the packet rule below. It separates
the exceptional word in which **all** rim determinants vanish.

| Rim sites | Theorem | Cells at each pole | Rim cells | Exterior nodes |
|---:|---|---:|---:|---:|
| 5 | `PairedCycles.Weak.five` | 3 | 2 | 5 |
| 7 | `PairedCycles.Weak.seven` | 5 | 4 | 7 |

Each theorem provides an oriented list of distinct tetrahedra, a cyclic
order and all required contacts. No cell uses both poles. See
[WeakCycles.lean](WeakCycles.lean) for the ternary statements and
[PairedCycles.lean](PairedCycles.lean) for the binary ones.

## Replay

Use Python 3.10 or newer with the standard library and Lean 4.19.0.
From this directory run

```sh
python3 -B check.py
```

If Lean is outside the search path, add `--lean /path/to/lean`.
To retain the compiled modules, add `--output /path/to/empty-directory`.
The checker compares the generated sources byte for byte, then compiles
all 18 modules in a clean directory with `--trust=0` and warnings treated
as errors. The import tests require 23 reports stating that the audited
theorems depend on no axioms. Closed computations use `decide +kernel`.
The only Lean dependency is the standard library.

A downstream use of the compiled modules is

```lean
import WeakCycles
open PairedCycles
namespace PairedCycles.Weak

example (w : Word) (h : Packet 7 w) (nz : ¬ Flat 7 w) :
    ∃ tour, check 7 tour = true ∧ Agrees w tour :=
  (seven w h nz).2

end PairedCycles.Weak
```

## Ternary packets and rotations

On each increasing five-set, list the five four-subsets in lexicographic
order. The omitted element runs from largest to smallest. The resulting
row of five signs must be one of the 21 possibilities in
[WeakDefs.lean](WeakDefs.lean). It may be all zero. Otherwise it consists
of a run of one nonzero sign followed by a run of the opposite sign,
with at most one zero between them. Either run can be empty.

The coverage proof uses two facts about any three entries read in order.
Equal ends force the same middle sign. A zero at either end forces equality
of the other two entries. Lean checks these statements for all legal rows.
A branch of the proof splits on a single determinant, propagates forced
signs and stops on a matching pattern, a contradiction or the all-zero
case. No choice changes a zero into a nonzero sign.

The patterns in [WeakRotation.lean](WeakRotation.lean) are

| Pattern | Positive choice of the common sign |
|---|---|
| P | `0123+ 0134+` |
| S | `1456+ 0146− 0134− 0123−` |
| T | `0146− 0134− 0123− 0456−` |

A negative choice reverses every displayed sign. A rotation adds a fixed
index modulo the rim size. The proof accounts for orientation when the
four labels are sorted again. The cyclic order is never reflected.

- [WeakCover5.lean](WeakCover5.lean) proves that every nonflat legal
  pentagon word admits a signed rotation of P.
- [WeakCover7.lean](WeakCover7.lean) proves a stronger alternative.
  Every nonflat legal heptagon word admits a signed rotation of S or
  two T rotations at adjacent starting sites with opposite signs.
  Consequently either sign of T can be fixed in advance.
- [WeakRouteP.lean](WeakRouteP.lean), [WeakRouteS.lean](WeakRouteS.lean)
  and [WeakRouteT.lean](WeakRouteT.lean) verify all 38 signed rotations.
  In each case only the prescribed nonzero signs are used in the rim
  cells of the tour.

The two coverage trees split at four and 330 nodes, respectively. The
heptagon proof has 648 successful leaves, twelve packet contradictions
and one flat leaf. The generator [generate_weak.py](generate_weak.py)
selects branches, and [weak_routes.py](weak_routes.py) supplies the three
initial lists. Use `python3 -B generate_weak.py --check` to compare the
outputs or omit `--check` to regenerate them. Lean checks every term.

## How many signed rotations are needed?

Here the catalogue consists only of the 28 signed rotations of S and T.
The upper and lower statements have different inputs.

- `Weak.Examples.standardCover` in [WeakCatalogue.lean](WeakCatalogue.lean)
  proves that 21 patterns cover all nonflat legal heptagon words. Use
  all fourteen signed S rotations and the seven T rotations at either
  fixed sign. Theorem `selectedCycle` turns any selection into a checked
  cycle.
- `Weak.Examples.twentyOne` in [WeakLower.lean](WeakLower.lean) proves
  that every subcatalogue recognizing all strict integer examples with
  the specified poles has cost at least 21. [WeakExamples.lean](WeakExamples.lean)
  checks the two base configurations by integer determinants. The first
  has only S at site 6 with negative sign. The second has only T at site
  5 with positive sign and T at site 6 with negative sign. The lower-bound
  proof checks the transformed coordinates directly. Fourteen examples
  force the fourteen S entries. Seven more force one choice from each
  of seven disjoint T pairs.

The geometric argument relating strict configurations to the packet rule
belongs to the paper. Neither bound asserts a minimum among arbitrary
tetrahedralizations or unrelated kinds of certificate.

## Binary coverage

The binary word assigns a Boolean to each increasing quadruple of rim labels.
Positive is `true`. Labels run from zero to `m − 1`.
[PairedCyclePacket.lean](PairedCyclePacket.lean) proves that the direct
count of changes is at most one exactly when there is no subsequence of
three signs with equal ends and a different middle sign.

At starting site `i` consider the signs of the cyclic quadruples
`(i, i+1, i+j, i+j+1)` for `2 ≤ j ≤ m−2`, reducing indices modulo `m`.
A cyclic rotation of four entries by one or three places reverses its
sign. The function `cyclicRead` accounts for this when it queries the word.
A *uniform fan* means that all these signs agree for some starting site.

The generated files [PairedCycle5.lean](PairedCycle5.lean) and
[PairedCycle7.lean](PairedCycle7.lean) separate the proof into two parts.

1. Theorems `fan5` and `fan7` split on individual signs. A branch ends as
   soon as it supplies a uniform fan or forces a forbidden three-term
   subsequence. For five sites there are nine splits and ten successful
   leaves. For seven there are 203 splits, 74 successful leaves and
   130 contradictions. No enumeration of realizable point sets is assumed.
2. Theorems `realize5` and `realize7` handle every starting site and either
   common sign. Each case provides an explicit closed route, a proof of
   its incidence conditions, and a proof that its rim tetrahedra have
   the indicated signs in the input word.

The proof generator [generate.py](generate.py) uses only
[fan-routes.json](fan-routes.json) and a short list of packet projections.
These inputs select proofs to try. Lean checks each resulting proof term.
To check the files without writing use `python3 -B generate.py --check`.
To regenerate omit `--check`. If the original enumeration outputs are
available, adding `--from-search DIR` compares the selected rows with
`DIR/win5.3.json` and `DIR/win7.5.json`. Only rows of length `m − 3` in
their sign lists are used. The enumeration outputs are unnecessary for replay.

## Meaning of the certificate

[PairedCycleDefs.lean](PairedCycleDefs.lean) specifies the following checks.

- A cell is an increasing list of four distinct vertices. Internally A
  and B have codes 0 and 1, and a rim site has code two plus its label.
  The pole cells have the fixed signs A-positive and B-negative. No
  vertex set repeats, and no cell contains the pole edge.
- Deleting successive vertices gives four triangular faces with alternating
  signs. The oriented boundary is exactly the pole triangles of the rim
  sides. Each boundary face occurs once. Every other face occurs twice
  with opposite signs.
- The cell list itself is the cyclic order. The final field of an A- or
  B-cell is its outgoing step. Zero means that the next cell shares an
  oppositely oriented triangular face. A value of `i+1` inserts exterior
  node `i` before the next cell and checks the two corresponding boundary
  faces. Every required node appears exactly once, including the check
  across the end of the list.
- The predicate `Agrees` equates the signs of all rim cells to the input
  word. In the ternary version an odd rotation exchanges the two
  nonzero signs and fixes zero. No rim cell can use a zero.

[Check.lean](Check.lean) imports the binary API and checks positive and
negative examples, including a repeated exterior node, a reversed cell
sign and a forbidden pole edge.

[WeakCheck.lean](WeakCheck.lean) imports the ternary API. Its tests
include a row with a zero, the all-zero row, and rejection of a rim
tetrahedron with zero determinant.

## Scope

Lean verifies the sign arguments, the finite oriented face and cycle
certificates, and the stated integer tests for the catalogue bounds.
Deriving the packet law from geometry, realizing the chain as a
face-to-face filling, and expanding exterior nodes into geometric paths
are separate parts of the mathematical proof. The all-zero word gives
the flat branch of the theorem. There is no claim here about a traversal
in that case, larger rims, or arbitrary convex three-polytopes.
