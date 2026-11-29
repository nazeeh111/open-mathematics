# Binary morphic avoidance of `ABCDADC.CDADCBA`

Let `f = (01, 23, 4, 21, 0)` be the morphism on `01234`, and write `b5`
for its fixed point starting with `0`. The first coding below gives
an infinite binary avoider by the closed descent computation. The
second coding gives the reversed factor language of the first.

| Candidate | Codewords for 0, 1, 2, 3 and 4, respectively |
| --- | --- |
| 1 | `0000`, `1011`, `0011`, `1101`, `10` |
| 2 | `0000`, `1101`, `1100`, `01`, `1011` |

Use Python 3.9 or later to run the infinite avoidance check.

```sh
python3 descent.py 1 --prune --certificate pruned-1.cert
```

Only a `CLOSED` result establishes avoidance for the specified candidate.
A finite prefix test and an `INCOMPLETE` result leave avoidance open.
The replay closed 452,836 states, of which 10,049 are binary-level
states and 442,787 are source-level states. The optional certificate
is a sorted list of the reached states, one state per line. The
SHA-256 digest of the uncompressed bytes is
`3d278fe0567837aa316af3acdbe198d1c21b0fb4313727bd747a00506533f2f5`.
The accompanying gzip file contains those exact bytes.

For an additional run, use `python3 descent.py 1 --arc-prune`. This
enables the repeat-context test and also removes unsupported choices
of boundary windows across every seam between long variable images.
A pair of candidate windows can support one another only if the
left window, the literal seam and the right window concatenate to a
factor. Actual endpoint windows support all their neighbors. This
run closed 419,749 states with digest
`bc4beeba356aaaf4fe2a03dcf3e6804440023ede28d4fc2e9d22cd3f8fabf700`.

## Why closure proves avoidance

At each state the fragments are words of literal symbols and live
variables. An occurrence in the level's infinite word requires every
fragment to be a factor under one non-erasing assignment to the live
variables, shared by all fragments. The binary level uses the candidate
image of `b5`, and the source level uses `b5`.

**Exact factor tables.** For a length `k`, start with the factors of a
prefix `f^n(0)` of length at least `k`. Close the set under taking
length-`k` factors of `f(u)` for members `u`. Each output factor of
length `k` intersects the images of at most `k` input symbols, since
every codeword is nonempty. For any sufficiently long input prefix that
cover can be extended to an input factor of length `k`. Induction over
the increasing prefixes shows the closed set contains all factors of
`b5`. Conversely its seed contains factors of `b5` and closure preserves
that property. For a binary coding, take all length-`k` factors of the
images of the exact source factors of length `k`, using the same cover
argument.

**Freeze.** If a live image is shorter than the level's threshold, fix
that variable to the corresponding literal word at once in every
fragment. The exact factor tables provide every possible short value.
A child is discarded if a literal run that changed in this step is
absent from the level's factor language. A fully literal fragment that
passes this check can be removed.

**Desubstitute.** The program checks that each fixed-length window
determines its codeword boundaries between the two chosen margins.
These checks use the images and boundary marks of exact source
factors of length one more than the window length. These parent
factors cover every possible occurrence of a window, including its
boundary marks, by the same nonempty-cover argument. The program
takes the first determined cut in a variable's first window and the
last determined cut in its last window. The cuts in between are
determined by the overlapping windows. Distinct codewords then give
a unique parent word between those cuts. Thus, for every long live
image, all copies allow the same decomposition
`prefix + morphism(parent image) + suffix`, with a nonempty parent
image. The prefix and suffix range over the finite lists extracted
from the window profiles. The code may try pairs that do not occur
together. An actual occurrence still yields one of the pairs tried.

The parent image is used as the variable's value in the next state.
The program enumerates every possible parent factor for the literal
pieces between consecutive parent images. It also checks the
literal pieces at fragment ends. Those pieces may start or end
inside a codeword, so it tries every appropriate partial-codeword
padding before taking a parent factor. Each literal piece is checked
as a source factor. The actual occurrence induces one of the
children enumerated by this process.

**Repeat-context test.** With `--prune`, each variable is also checked
against its immediately adjacent literal runs in all fragments. For
a long image, its fixed-length prefix must fit every left context,
and its fixed-length suffix must fit every right context. The two
families can be checked separately because each requirement is
necessary. For a shorter image, at least one exact value must fit
the two contexts simultaneously at each location. If neither test
passes for a variable, the state has no occurrence. The projection
lengths are six binary symbols and four source symbols. All tests
use the exact factor tables.

If an occurrence were present, its states would always have one
of these applicable transitions. A freeze decreases the live
variable count. Desubstitution from the binary level moves to the
source level. At the source level every desubstitution decreases
the total length of live images, because at least one boundary
margin is positive, and the morphism is non-erasing. These three
measures in lexicographic order cannot decrease indefinitely.
Closure checks that the initial state has no reachable fully
satisfied terminal state. Therefore closure excludes every occurrence.

The descent method follows Cassaigne's approach. Hughes's
[related two-level application on the same source word](https://mathdiscoveries.org/results/transitive-tournament-five)
uses a different binary coding and a different formula.

## Finite screening

```sh
c++ -std=c++17 -O3 -Wall -Wextra -pedantic screen.cpp -o screen
c++ -std=c++17 -O3 -Wall -Wextra -pedantic exact.cpp -o exact
./screen mixed b5 1 4 400 15
./screen scan z3 9 400 15
```

The mixed scan checks every coding with nonempty codewords of lengths
1–4 up to simultaneous binary complement. The uniform scan on `z3`
uses the Ochem–Rosenfeld morphism `0 → 01, 1 → 2, 2 → 20`. Widths 1–10
all had a witness on the screened prefix. The other two mixed
`b5` codings that survived bounded screening,
`(0001,10,11,11,00)` and `(0111,10,00,11,00)`, both admit the
assignment `(A,B,C,D)=(0,1100001001110000110111100,111000,01)`.

`exact` accepts `WORD [MAX_IMAGE]` and returns start positions for
the two fragments followed by the four variable images. Omit the
optional cap for an exhaustive check of the given finite word.
