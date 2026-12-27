# Verification of the binary construction

## Contributions

Nazeeh Abdul-Hadi is the author of the [manuscript](paper.pdf) and set
the verification requirements. OpenAI Codex helped derive the marked
descent, write and test the verification programs, formalize the result
in Lean and prepare the manuscript.

## Mathematical target

The two fragments are `ABCDADC` and `CDADCBA`. A *single* assignment
of nonempty images to A, B, C and D must make both words factors of the
ambient word. Each fragment has its own starting position. No separation,
ordering or upper bound is imposed on these positions or on the image
lengths. The variable B occurs once in each fragment, for a total of two
occurrences.

The exact source is Ochem and Rosenfeld, *Avoidability of palindrome
patterns*, [§1 and Theorem 25(2)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i1p4/pdf/#page=14).
They give a ternary witness and suggest binary avoidability. The answer
here is a binary word, together with impossibility over any smaller
alphabet. See the [literature check](STATUS.md).

## Statements and assumptions

The theorem in [IndexTwo.lean](lean/IndexTwo.lean) is

```lean
theorem ochem_rosenfeld_index_two (k : Nat) :
    (∃ w : InfiniteWord (Fin k), Avoids w) ↔ 2 ≤ k
```

In the same namespace, `FormulaAvoidability`, the theorem
`firstCandidate_avoids` identifies the witness, and
`binary_formula_avoidable` gives the existence statement.
`unary_unavoidable` proves that every infinite unary word contains the
formula. There is no infinite word on an empty alphabet. The downstream
[acceptance checks](lean/AcceptanceIndex.lean) expand both occurrences
of the factor predicate and quantify the two starting offsets separately.

The two words in [the definition of an occurrence](lean/FormulaAvoidability.lean)
use exactly the same list variables. An infinite word is a function on
the natural numbers, and the factor predicate compares every letter in
a finite interval. The [prefix construction](lean/MorphicLimit.lean)
defines the source by the growing sequence of finite iterates. Its
concrete binary coding is `codingOne`. An occurrence in the limit gives
both fragments in one finite coded iterate with exactly the same images.
The [alphabet argument](lean/Alphabet.lean) uses a retraction onto two
letters for the upper bound on all larger alphabets.

## Why the finite search is sound

1. **Choose a minimal witness.** A witness can be chosen minimal in the length of
   A within a finite stage. When A and C have a common first letter or a
   common last letter and both images have length at least two, moving
   that letter to the two neighboring variables shortens both fragments.
   This leaves two singleton cases and four crossed-context cases.
   [Proof](lean/MinimalOccurrence.lean) · [Initial classes](lean/Initial.lean)
2. **Find the common block boundaries.** Each symbol remembers its source letter and its
   two block-boundary flags. Equal unmarked words have equal retained
   marked interiors. The finite window check extends to arbitrary lengths
   by overlap. Both very short words and words touching the ends of
   iterates are included. The marked flags distinguish a partial initial
   block from a full one. [Cuts](lean/MarkedCuts.lean) ·
   [Coverage](lean/WindowTable.lean) · [Profile](lean/Profile.lean)
3. **Project the fragments.** A frozen image contributes a single literal. A live image
   contributes two endpoint descriptors that may overlap. Each gap between
   live variables uses at most one endpoint from each adjacent copy.
   Matching all occurrences with their shared body gives a common
   nonempty assignment at the preceding stage.
   [Aligned blocks](lean/Aligned.lean) · [Marked rows](lean/MarkedRows.lean)
   · [Projection of a realized state](lean/Realizations.lean)
4. **Check local factors.** A bit position is a possible start in a finite
   reference tape. The tapes have 2,960 binary symbols and 2,091 source
   symbols. The proof covers all marked factors through lengths 100
   and 44 respectively. All consulted gap widths are bounded before the
   transfer. For a true placement, tests on already assigned portions
   cannot fail. [Reference tapes](lean/GroundTape.lean) ·
   [Bit masks](lean/BitBoard.lean) · [Search](lean/Trials.lean) ·
   [Domain coverage](lean/Branch.lean)
5. **Account for every possible reading.** For a fully assigned gap the support of
   all its positions must be covered by masks for the proposed readings.
   The proof checks the parent color at each marked block start and at
   the first position of a partial initial block. Entries are selected
   by arithmetic lookup hints. A lookup is accepted only after coverage
   has been established. [Projection masks](lean/Answers.lean) ·
   [Lookup soundness](lean/Chart.lean)
6. **Check the proposed successor.** A square in one raw pattern implies a genuine
   nonempty square. In the other cases, a proposed successor with
   absorbed literal context is expanded back to the original patterns.
   The checker compares all updated colors and both complete patterns.
   The numerical code of a list of patterns is proved injective. Each
   proposed index must be in range.
   [Encoding](lean/Packed.lean) · [Substitution](lean/Compress.lean) ·
   [Successors and induction](lean/Catalog.lean)
7. **Descend on the stage number.** Every source state has a fragment of length at least
   two. This excludes a realization at the initial one-letter stage.
   Any later realization gives a realization at the preceding stage.
   The same transfer from any of the six coded initial classes implies
   a realization of a source state. Every case is checked for arbitrary
   assignments. [Connection to the infinite word](lean/Machines.lean)

## Data and reproducibility

| Data | Size |
|---|---:|
| Source dictionary for 3-symbol cuts | 13 parent rows |
| Source dictionary for 10-bit cuts | 41 parent rows |
| Words requiring literal treatment | 7 source, 56 binary |
| Proposed gap readings grouped by support | 84 source, 177 binary |
| Source states descended from the square problem | 77 |
| Direct additional states from the six initial cases | 577 |
| Further source states | 2,219 |
| Total number of source states | 2,873 |
| Distinct projected patterns with endpoint colors before simplification | 9,836 |

From [lean/](lean/), run `python3 -B rebuild.py` to regenerate the
data and compare the source files byte for byte. The generators are
ordinary Python programs using the standard library. Changing an order
or a hint does not bypass any proof. A different family or a different
order may give the same conclusion if it also passes all tests.

## Independent finite check

Run `python3 -B check_marked.py` from the problem root. This program
was adapted from a separate automated review. It reads the packed Lean
data without importing any generator. It reconstructs the marked tapes,
searches for the literal strings directly, tests the anchors at every
matching position, and changes the slot order on a subset of cases.
It compares each proposed list of gap readings with the exact set of
parent words and checks the resulting transitions. The following counts
include repeated outcomes.

| Level | Shapes across all states | Complete assignments | Combinations of readings |
|---|---:|---:|---:|
| Binary | 96 | 3,077 | 6,072 |
| Source | 45,968 | 4,156 | 6,228 |

Two controls exercise genuine failure modes. Changing the low bit of
the proposed transition from 8 to 9 for a colored square fails the
expansion or endpoint test. On a strip beginning at position 10 of the
source reference tape, omitting a partial initial parent replaces the
reading `1` by the empty string. The direct search detects the difference.
These checks provide additional computational evidence. The Lean proof
uses no claim made by this program.

## Kernel verification

The [verification transcript](lean/verification.txt) lists the compiler
checks, restarts, kernel replay and axiom audits. The [SHA-256 manifest](lean/sources.sha256)
uses paths relative to the Lean directory.

The proof uses Lean 4.19.0 and the bundled standard library. From
`lean/`, run `sh check-index.sh`. Its fresh build compiles 43 core
and control modules, 53 generated batches of finite checks and
four assembly and acceptance modules. Every finite Boolean verdict
used in the proof is reduced in the kernel. The final inference in
[IndexTwo.lean](lean/IndexTwo.lean) supplies the two families of checks
to `avoided_of_test`. This leaves no hypotheses on the construction.

The [audit utility](lean/AuditIndex.lean) imports `AcceptanceIndex`
and the separate control tests. It checks that all four named roots
are local theorems. A dependency on unsafe or partial code, a local
logical axiom or a dependency on any unapproved axiom causes rejection.

The audit replays each module over a fresh environment initialized with
`Init` and `Std`. Only the checked kernel state passes between modules.
Lean compares the constructors and recursors with those regenerated by
the kernel. The audit then repeats the dependency checks.

The clean build resumed after interruptions. The initial source and
binary batches were compiled in separate directories over matching
core inputs. The first two source batches were regenerated with the
distinct helper names described below. The release build assembled
the matching objects, compiled the remaining consumers and checked
all transitive source and object records. A separate inventory of the
100 objects found 3 repeated equation lemmas with identical types
and bodies.

An interrupted preliminary replay supplied no evidence for this run.
The final process invoked the public `AuditIndex.lean` in `paired` mode
with only the assembled directory on `LEAN_PATH`. All 100 modules
were present before it started. The published transcript gives the
accepted compiler checks followed by the full output of that process.
To rebuild the objects in a single fresh directory and perform the same
replay, run `sh check-index.sh paired` from `lean/`.

The verification run checked SHA-256 digests of the proof sources
and compiled objects. It also compared the Lean executable and standard
library inputs before and after replay.
The shared core was checked once over
fresh `Init` and `Std`. The source and binary batches were rechecked
in separate extensions of that immutable environment. The join copied
logical declarations only from those verified kernels and compared
names, types and bodies with the originals, including binder names.
Lean then replayed the two aggregation theorems and the three
theorems in [IndexTwo](lean/IndexTwo.lean). The fourth audited
theorem, `unary_unavoidable`, was replayed in [Alphabet](lean/Alphabet.lean)
as part of the shared core. The compiler checked the anonymous examples
in [Controls](lean/Controls.lean) and
[AcceptanceIndex](lean/AcceptanceIndex.lean) when it built those
modules. Both modules occur in the replay transcript with zero stored
logical declarations.

Some imported modules independently generate the same equation lemma
for a shared definition. The auditor checks the complete type and body
of each copy against the kernel declaration and replays one copy per
name. Conflicting generated proofs cannot be identified in this way.
The first two source batches use distinct helper names for source and
binary indices below 96 to prevent such a conflict.

On 27 December 2026, Lean rechecked 3,312 local logical declarations
in 100 modules. It excluded 4,097 unsafe or partial
compiler implementations. None were dependencies of the four theorems.
The axiom sets before and after replay were identical.

| Root under `FormulaAvoidability` | Transitive axioms |
|---|---|
| `firstCandidate_avoids` | `propext`, `Classical.choice`, `Quot.sound` |
| `binary_formula_avoidable` | `propext`, `Classical.choice`, `Quot.sound` |
| `unary_unavoidable` | `propext`, `Quot.sound` |
| `ochem_rosenfeld_index_two` | `propext`, `Classical.choice`, `Quot.sound` |

Two negative controls exercised the audit. A local axiom supplying a
proof of falsehood caused rejection. The audit also rejected a request
to treat `FormulaAvoidability.Occurs`, a definition, as a theorem.

A separate scan counted 6,411 source shapes with nonempty domains
among the 45,968 possible state and shape pairs. It reproduced the
4,156 terminal assignments. Both the scan and the [kernel check](lean/README.md)
rejected a malformed guide for state 96.

Python 3.10 or later regenerates 63 Lean sources, including the 53
batches. This byte comparison also passed in the C locale with
Python's UTF-8 mode and locale coercion disabled. The generators write
the Unicode Lean text explicitly as UTF-8. A negative control changed the partition parameter from 285 to 284
in one subproof for binary case 94. Regeneration rejected the changed file.
Temporary directory removal is best effort on restricted filesystems.
A failed generator or any difference in the source files forces an error.

## Other evidence

The separate C++17 inverse-morphism verifier regenerates the 770,181-state
archive. Its [replay script](checker/replay.sh) also checks a positive
input and an intentional state limit. The expected SHA-256 digest of the
uncompressed file is
`48f3bf05503d001f958db7fd42af9201359c94a58905ef7a27c93132ec9ec282`.
The older Python computation has 452,836 states. The marked proof uses
different states from either external implementation.

For the auxiliary sharp length-50 statement, direct enumeration of the
49-symbol example in the manuscript gives 225,170 choices of a first
offset and four positive image lengths that fit. Exactly 890 produce
the first fragment. None also produces the second fragment. Appending
0 creates a constant triple. Appending 1 gives a witness starting at
offsets 37 and 40 with images `1,00,1,10`, in order A through D.
A separate [tree verifier](check_tree.py) decodes the certificate
in the original Lean source. Its 21,415 splits have 8,774 triple leaves
and 12,642 leaves with checked occurrences. Run `python3 -B check_tree.py`
at the problem root to verify them and test each of the four survivors
of length 49 by a direct search. The length-50 theorem concerns words
with neither constant triple.
The second coding and finite-morphism searches are separate results.
