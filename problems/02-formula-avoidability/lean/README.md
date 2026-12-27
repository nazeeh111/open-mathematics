# Lean 4 verification

The development uses Lean 4.19.0 and its bundled standard library.
There is no mathlib dependency. The [toolchain file](lean-toolchain)
selects the version for elan. The regeneration check uses Python 3.10
or later. Run the following from this directory.

```sh
python3 -B rebuild.py
sh check-index.sh
```

The first command regenerates the candidate data and proof batches in a
temporary directory, then checks the committed sources byte for byte.
The second compiles the proof in a fresh object directory with warnings
treated as errors. It prints the directory path and keeps the objects
for further checks. The reduction-heavy checks and the second kernel
pass can take hours on a busy machine. By default both run sequentially.
The optional command `sh check-index.sh paired` also compiles sequentially,
then uses two kernel branches to replay the independent source and binary
checks. Both branches begin from the same verified core.

[IndexTwo.lean](IndexTwo.lean) proves avoidance for the concrete
binary word and characterizes every possible finite alphabet size.
The main theorem in namespace `FormulaAvoidability` is

```lean
theorem ochem_rosenfeld_index_two (k : Nat) :
    (∃ w : InfiniteWord (Fin k), Avoids w) ↔ 2 ≤ k
```

[VerifySource](VerifySource.lean) supplies the complete source induction
over 2,873 states. [VerifyBinary](VerifyBinary.lean) covers all 16 shapes
for each of the six initial cases. Both aggregate all the required
ranges from [Checks](Checks/). No integer bound on substitution lengths
occurs in the conclusion. [AcceptanceIndex](AcceptanceIndex.lean)
checks the statement again with the two factor quantifiers expanded.
[Controls](Controls.lean) tests a missing successor family, a one-letter
base case and the binary block boundaries.

[AuditIndex.lean](AuditIndex.lean) requires four local theorem declarations.
It walks types and bodies transitively before and after the kernel replay.
It rejects local logical axioms and every dependency on unsafe or partial
code. Lean can emit unsafe declarations for compiler specializations.
The audit omits these from the replay and permits no logical use of them.
The only permitted axioms are `propext`, `Classical.choice` and
`Quot.sound`. See [verification.md](../verification.md) for the recorded
outcome.

The [build transcript](verification.txt) records the accepted checks,
the interrupted runs and the final kernel audit. The [source manifest](sources.sha256)
covers the Lean files, toolchain pin, scripts and the older auxiliary
certificate generator. To verify the relative file hashes, run
`shasum -a 256 -c sources.sha256` from this directory. The formal
transcript covers 100 modules, including the separate control tests.

## Proof organization

| Layer | Files | Purpose |
|---|---|---|
| Statement | [FormulaAvoidability](FormulaAvoidability.lean), [MorphicLimit](MorphicLimit.lean), [Alphabet](Alphabet.lean) | Shared substitution, independent factor positions, nested limits, monotonicity of alphabet size and the unary obstruction |
| Normal form | [MinimalOccurrence](MinimalOccurrence.lean), [Initial](Initial.lean) | Reduction to six guarded cases |
| Marking | [MarkedDescent](MarkedDescent.lean), [MarkedCuts](MarkedCuts.lean), [Aligned](Aligned.lean), [MarkedRows](MarkedRows.lean) | True source parents, interior agreement, whole-block boundaries and projection of each occurrence |
| Finite language | [FactorCover](FactorCover.lean), [WindowTable](WindowTable.lean), [Profile](Profile.lean), [GroundTape](GroundTape.lean) | Coverage of all factors used by the local tests |
| Positions | [BitBoard](BitBoard.lean), [Piece](Piece.lean), [Answers](Answers.lean) | Exact bit tests on positions and correctness of proposed gap readings |
| Assignment | [Guard](Guard.lean), [Carrier](Carrier.lean), [CompileRows](CompileRows.lean), [Realizations](Realizations.lean) | True assignments survive the finite descriptor choices and share a decoded image |
| Search | [Trials](Trials.lean), [Branch](Branch.lean), [Fast](Fast.lean), [Eligible](Eligible.lean), [Chart](Chart.lean) | Pruning, assignment order, shape coverage and checking all possible parent rows |
| Target state | [Packed](Packed.lean), [Compress](Compress.lean), [Catalog](Catalog.lean) | Injective pattern codes, square reduction, context absorption, color checks, base case and stage induction |
| Assembly | [Machines](Machines.lean), [Blocks](Blocks.lean) | Connection of the finite predicates to the infinite avoidance statement |

The [verification note](../verification.md) relates these definitions to
the primary source. The older [DescentInterface](DescentInterface.lean)
uses a decreasing length sum for the C++ algorithm. In the marked
descent, each step goes to the preceding source iterate. This also
handles words whose two discarded endpoint lengths are zero.

[ExactBlocks](ExactBlocks.lean) joins adjacent proof intervals. It verifies
the starting points and lengths with natural-number equalities. This keeps
Lean from reducing large finite tests merely to compare their indices.

[MaskFilter](MaskFilter.lean) computes the masks immediately before and
after a slot. Sibling choices share these two masks. It skips a choice
when the three masks have no common position after the necessary shifts.
The theorem `screened_eq` proves this step preserves the original test
for each choice, including repeated occurrences of a slot.

[Guided](Guided.lean) reads optional search hints supplied by
[build_guides.py](build_guides.py). Each source literal uses one position
and a variable contributes at most three positions to any one gap.
The width bound is checked on the pattern before exploring assignments.
A branch can stop at a claimed
obstruction only after checking a contiguous interval of assigned pieces
and finding that it has no placement. Otherwise the checker visits the
whole domain of the next slot. The slot order must fill every slot on
the way to a terminal check. The theorem `range_ok` establishes the
same `Checked sourceTest` statement as direct evaluation.

A negative control supplies a malformed instruction to source state 96.
Once the objects have been built, the following check can be run in a
separate Lean file with `LEAN_PATH` set to the printed object directory.

```lean
import Guided

open FormulaAvoidability.B5.Marked

set_option maxHeartbeats 0
set_option maxRecDepth 65536

example : Guide.sourceCheck 96 16777217 = false := by
  decide +kernel
```

## What the generators may choose

- [generate_profiles.py](generate_profiles.py) writes finite marked
  window dictionaries and candidate cuts. The two generated modules
  check their own factor coverage and synchronization.
- [generate_boards.py](generate_boards.py) writes the position masks
  of the two reference words. [BoardData](BoardData.lean) proves
  equality with the actual recursively defined tapes.
- [generate_domains.py](generate_domains.py) writes tables for common
  endpoint constraints. [SourceOptions](SourceOptions.lean) and
  [BinaryOptions](BinaryOptions.lean) compare every cached domain to
  the complete definition.
- [discover.py](discover.py) searches for states. It uses the same six
  cases as the formal statement and assigns slots in an order chosen
  to eliminate impossible local contexts early. Different hints are
  permitted. Any successful branch has exhausted all slots.
- [generate_charts.py](generate_charts.py) writes the proposed readings.
  [SourceReplies](SourceReplies.lean) and [BinaryReplies](BinaryReplies.lean)
  prove their support equalities. Each use of a lookup checks that the
  row covers all surviving starting positions for the given gap.
- [generate_catalog.py](generate_catalog.py) writes
  [FamilyData](FamilyData.lean). Both the choice of slot order and the
  hash lookup of an intended successor are hints. The proof needs no
  injectivity assumption on the hash and no external certificate oracle.
  A proposed transition is checked against the physical rows and
  the explicit range of indices.
- [generate_checks.py](generate_checks.py) groups consecutive indices.
  The arithmetic coverage lemmas ensure there are no omitted cases.
  In the largest binary searches, a further partition at one slot
  reduces the peak memory used by a single kernel computation. Every
  residue class of a positive modulus is checked separately.

## Supporting results and the length-50 obstruction

[FormulaAvoidability](FormulaAvoidability.lean) proves that infinite
binary avoidance is equivalent to finite avoidance at every length.
It also shows that a factor `(rs)³r` with both parts nonempty realizes
the two fragments at the same position by setting A = C = r and
B = D = s. Every eventually periodic word contains the formula.

The [original examples](Acceptance.lean) include an overlapping
occurrence in the eighth iterate of `0 → 01, 1 → 2, 2 → 0` starting
from 0. The images `0, 1012, 0, 120` give the two fragments at
zero-based offsets 4 and 9. The last rule differs from the ternary
morphism in [Ochem and Rosenfeld's theorem](../STATUS.md).

The following separate compilation checks the original statement and
descent examples and the universal length-50 obstruction. The generated
cube tree can take substantial time to reduce.

```sh
set -e
lean_build=$(mktemp -d)
export LEAN_PATH="$lean_build"
for module in FormulaAvoidability MorphicLimit FactorCover DescentInterface \
    CubeCertificateCore CubeCertificateData CubeObstruction
do
  lean -j1 -o "$lean_build/$module.olean" "$module.lean"
done
lean -j1 Acceptance.lean
lean -j1 AcceptanceDescent.lean
lean -j1 AcceptanceCube.lean
```

[CubeObstruction](CubeObstruction.lean) proves that every binary word of
length 50 contains 000, 111, or a shared formula occurrence. The tree
checks positive leaves against the two fragments with the same images.
Regenerate it with a C++17 compiler.

```sh
c++ -std=c++17 -O3 -Wno-return-type generate_cube_certificate.cpp -o "$lean_build/generate"
"$lean_build/generate" | diff - CubeCertificateData.lean
```

The [witness check](../check_witness.py) tests the length-49 word
`0010011001011001100110101001001100101100110110100` and both of its
one-symbol extensions. The [exact finite search](../candidates/exact.cpp)
returns `-1 -1` on the word. The main infinite construction depends on
none of these length-50 calculations.
