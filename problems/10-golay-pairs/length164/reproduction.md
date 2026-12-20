# Checking the length-164 exclusion

[Paper](golay164.pdf) · [LaTeX](golay164.tex) · [arXiv source package](golay164-arxiv.zip) · [Input counts](certified/counts.json) · [Opposite traversal](certified/transpose.json) · [Sign table](certified/signs.tsv)

The input is **two binary rows of length 164**. At every ordinary lag $d=1,\ldots,163$, sum the two products over $0\le i<164-d$. No subscripts wrap. The argument consists of a mathematical reduction, exhaustive native computations, and exclusions of their remaining sign cases. The same distinction applies to the separate replay of the published exclusion at 82.

## What the checks establish

* The paper derives the mirror rule, two signed rows on disjoint supports, the binary selector identity, multiplicity restrictions, a normalized list of cases and the analytic descents. In particular the first mask can be required to have the greater sum of the two nonlinear multiplicities. The opposite order for the two factors still matters.
* [domain_check.py](domain_check.py) tests the factorization and the two irreducibles by direct trial division. It counts the first masks independently by imposing divisibility on 164 unknown coefficients, recomputes the fourth-power congruence by folding at eight sites, and checks its action on the constant term and all 40 directions. It verifies the 25 representatives after exchange. Among them, two have both nonlinear multiplicities four, one has both two, 18 give high-multiplicity searches and four give balanced searches.
* The first traversal covers 8,583,643,134 first masks in the high-multiplicity cases, including one regular mask, and $3\cdot 2^{40}$ raw labels in the balanced cases. The two counts occur **at different stages** of the coprimality test. The opposite traversal covers $4\cdot 2^{40}$ second-mask labels in the balanced cases. It does not use the phase congruence. Each traversal finds the same set of 303 nonregular ordered pairs there.
* [receipt_check.py](receipt_check.py) verifies all 1,674 primary intervals, high input totals, extreme prefix counts, full polynomial identities, regular counts, and digests including the prior $(4,1)$ calculation. It generates the two large regular families from their phase description and enumerates the partner space for each explicitly represented first mask by building equations directly from its ordinary edges. [transpose_audit.py](transpose_audit.py) verifies all 1,024 opposite intervals and similarly reconstructs the ordinary partner spaces at every emitted second mask.
* [lag_certificates.py](lag_certificates.py) reads one certificate per line of the corresponding TSV. A hexadecimal integer encodes a subset of positive lags for the parity and modulo-eight cases. The exact method uses a bad lag, or a binary tree with a bad lag at each leaf. The checker recomputes incidences or the squarefree expansion and checks the contradiction. An independent character computation in the receipt check tests the cases that pass parity.
* Lean 4 independently checks the parsed inputs for all 2,635 sign cases. It starts the sign exclusions from the integer binary and aperiodic predicates. The enumeration, assembly of the archive from the native outputs and all implementation-level optimizations are external to Lean.

The receipts record computations. They cannot by themselves establish that a program reported every output. The full reproduction commands below rerun the traversals and the independent checks.

## Direct check on the original binary rows

From the problem directory run the following with Python 3.10 or later.

~~~sh
python3 -B length164/direct_signs.py
~~~

[This independent verifier](direct_signs.py) reads just the TSV tables and the JSON lag selections from the archive. It solves no mask search. It checks the original binary lags for all 76 records at 82 and all 2,635 at 164. It also compares its bit counts with literal sums on all 16 joint sign choices of a length-eight control.

Let $S$ mark agreement and $T$ mark agreement with the second row reversed. Each mask chooses one of each pair of reflected sites. For $i\in S$ set $X_i=Y_i=1$, $X_{n-1-i}=(-1)^{T_i}$ and $Y_{n-1-i}=-X_{n-1-i}$. Independently negating all four values in any reflected pair gives every signing of these masks. At a lag $d$, the contribution from a pair with just one endpoint in $S$ is zero. Each pair of sites of $S$ at distance $d$, together with its reflection, contributes zero if their $T$ bits differ and $4X_i X_{i+d}$ if their $T$ bits agree.

On any affine space of these sign choices over the binary field, each lag sum is therefore a sum of terms $4\epsilon\prod_{i\in A}(1-2u_i)$, with $\epsilon$ a sign and $u_i$ the free bits. Modulo 16 the terms of degree two and higher vanish. Modulo 32 the terms of degree three and higher vanish. A multilinear polynomial of degree at most $k$ is determined by its values on inputs with at most $k$ ones, by subtraction on subsets, over either ring.

For a parity certificate the selected lag sum is 8 modulo 16 on the base point and every single change. For a second-stage certificate the verifier first restricts the affine space by enforcing each individual lag modulo 16. A selected sum is then 16 modulo 32 on the base point and every single and double change. The remaining record at 164 has a constant original lag-four sum of **$-288$** throughout its affine space. The checker groups the original signed products by their actions under the remaining generators. All nonconstant groups have sum zero. The factor of four compared with the paper's $-72$ comes from the two sign splittings. These contradictions are independent of how the lag subsets were found.

## Replay stored evidence

Use Python 3.10 or later with assertions enabled, from `problems/10-golay-pairs`. No third-party Python packages are required.

~~~sh
set -eu
python3 length164/replay.py
python3 finite_lengths.py 169 --rows
~~~

The second command constructs witnesses at the 17 lengths in the family, checks their ordinary lags and lists the other lengths requiring a finite exclusion. It relies on the stated earlier classifications for those other exclusions. At length 164 there are 2,622 linear contradictions, 12 modulo-eight contradictions and 1 exact lag case. The archived lag files are [lags.jsonl](certified/lags.jsonl) and [lags82.jsonl](certified/lags82.jsonl).

A separate replay of the short case enumerates $2^{20}$ folds twice. [check82.py](check82.py) enables half-length 41 in a temporary copy of the ordinary product program, runs the independent cyclic program, and compares their full ordered output and counters. The [ordinary program output](certified/82/fold.jsonl) and [cyclic program output](certified/82/cyclic.log) contain all masks and both sets of counts. The default replay rereads them. The [short receipt](certified/short.json) records 76 mask pairs, with 68 parity and eight modulo-eight exclusions. This independently checks the result of Borwein and Ferguson.

~~~sh
set -eu
mkdir -p .run
work=$(mktemp -d .run/length164.XXXXXX)
python3 length164/replay.py --work "$work" --stage short
python3 length164/replay.py --work "$work" --stage controls
~~~

The controls build the native sources. They compare selected intervals with full scalar elimination, include known positive mask outputs in both traversals for each balanced orientation, and exercise the regular second-mask exception. A positive mask control still fails the subsequent sign tests.

## Repeat the 18 high-multiplicity cases separately

The [targeted comparison](compare_high.py) permits a fresh check of all 138 high intervals without waiting for the two full balanced traversals. From the problem directory, start with a separate work directory. The last two commands add optional samples of the first mixed interval in each orientation.

~~~sh
set -eu
mkdir -p .run
work=$(mktemp -d .run/high164.XXXXXX)
python3 -Bu length164/replay.py --stage high --threads 5 --work "$work"
python3 -B length164/compare_high.py "$work"
python3 -Bu length164/vector_run.py "$work/mixed" "$work/bin/mixed" 3 --first 0 --stop 1 --threads 6
python3 -B length164/compare_high.py "$work" --mixed-samples
~~~

The comparison checks the local build hashes, every interval statistic, and the full list of raw output rows in each interval against the archive. The high intervals visit 8,583,643,134 masks and emit 8,472 raw rows. These include regular cases removed before the 2,332 sign tests. Each mixed sample covers $2^{25}$ prefixes and emits no rows. The full archive replay checks the partner equations and the regular reductions.

## Rerun every positive balanced prefix

From the same work directory, the [positive-prefix check](positive_prefixes.py) recovers all the balanced outputs that require signs. It needs only the binaries from the build stage and the sign table.

~~~sh
python3 -Bu length164/positive_prefixes.py "$work"
~~~

The program takes all 303 nonregular balanced pairs, divides the two masks by their claimed factors and checks the ordinary polynomial identity. It groups the results by each native search prefix. For the first traversal the prefixes are the low 34 or 32 bits of the first quotient after omitting its initial bit. For the opposite traversal they are the low 33 bits of the second mask after omitting its initial bit. The program regenerates every extension at each selected prefix. The full sets of nonregular output triples must agree.

| Multiplicity tag | Primary prefixes | Opposite prefixes | Outputs per traversal |
|---|---:|---:|---:|
| 042 | 92 | 92 | 109 |
| 132 | 39 | 42 | 43 |
| 312 | 46 | 46 | 50 |
| 402 | 84 | 78 | 101 |
| Total | 261 | 258 | 303 |

These checks use the known outputs to select prefixes. The two full traversals establish that the other prefixes do not contribute further nonregular outputs.

## Recompute all intervals

Use a 64-bit C++17 compiler supporting unsigned 128-bit integers and 128-bit vector operations. The original computations used Apple Clang on arm64 with the compact vector eliminations. The jobs are CPU searches. No GPU or external solver is required. The following is the expensive part of reproduction.

~~~sh
set -eu
mkdir -p .run
work=$(mktemp -d .run/rebuild164.XXXXXX)
python3 -u length164/replay.py --stage all --threads 8 --work "$work"
~~~

For a staged run, use the same directory and replace `all` successively with `short`, `controls`, `high`, `mixed`, `fourth`, `opposite` and `compare`. The directory pins the local executables. A restart with the same directory skips completed intervals. Start a new directory for a changed source or executable. The final comparison uses exact decoded records and excludes build-specific executable digests. Machine-dependent Lean object hashes are likewise excluded from the cross-build comparison below.

For distributed reproduction first build locally with `--stage build`. Within one build the four native drivers admit disjoint half-open ranges via `--first I --stop J`. The following gives the command prefixes and full ranges. Use the same number of threads or append `--threads N`. All workers writing to one directory must use the same binaries. Let each interval have a single writer.

| Command after `python3 length164/` | Range of job numbers |
| --- | --- |
| `unbalanced_run.py "$work/unbalanced" "$work/bin/high"` | $[0,138)$ |
| `vector_run.py "$work/mixed" "$work/bin/mixed" 3` | $[0,512)$, both orders |
| `vector_run.py "$work/fourth" "$work/bin/fourth" 4 --fix 32 --width 24` | $[0,256)$, both orders |
| `transpose_run.py "$work/dual" "$work/bin/opposite" A W` | $[0,256)$ for each $A=3,4$ and $W=0,1$ |

The vector program arguments 3 and 4 select mixed and fourth powers respectively. The build uses `-DFIX=34` for `vector.cpp` and `-DFIX=32` for `quarter.cpp`. When invoking the fourth-power runner directly, supply `--fix 32 --width 24 --stop 256` to match all 512 recorded intervals. In the last row supply the four combinations of the two integer arguments. The input label is the low 40 nonconstant bits of $T$, including all four patterns without the phase test. The vector programs instead label the low free bits of $h=S/P$. Within a fixed orientation the intervals partition the low prefix, and each job visits all extensions of those bits. Fourth powers use the 39 free bits left after inserting label bit 38. The high jobs use their own prefix lengths. The high cases with a known regular partner test for the existence of a second partner by testing for a kernel. The earlier [split proof](split.md) and the current traversal have different label orders. The audit converts the labels before comparing.

### Archive formats

Bit $i$ is the coefficient of $z^i$. The three-character decimal tag means the multiplicity triple $(a,b,u)$ in the paper, preserving a leading zero. Nonregular ordered pairs have four TSV fields consisting of the tag, $S$, $T$ and the sign method. The short-case table uses a fold seed in place of the tag. Its selector bits have the same convention.

[cover.jsonl.gz](certified/cover.jsonl.gz) has one JSON object per primary interval. In high cases the output records $h$ and the free lower bits of $k$ in hexadecimal. In balanced cases it records the natural label, $h$ and $k$, with the large family $T=J/(1+z^2)$ compressed to a count and the digest of the complete output. Each fourth-power orientation has exactly 1,047,552 such pairs. The verifier inserts them before checking the digest. The repeating default $T=J_{82}$ in the high cases is removed analytically. The independent [transpose.json.gz](certified/transpose.json.gz) records the second label, $k$ and $h$. Both transcripts retain the interval statistics. No timing data enters the equality tests.

## Lean 4 verification

Use Lean 4.19.0 from the problem directory. The sign and ordinary row proofs only need the Lean distribution. Run from a clean tree. Each proof batch includes its TSV fragment as a string, and the kernel checks the parse. The aggregate theorem quantifies over those fragments. The Python driver verifies that concatenation in order reproduces the exact archive bytes. It checks the reported axioms and compares source and table hashes to the [82 receipt](certified/lean-82.json) and [164 receipt](certified/lean-164.json).

~~~sh
set -eu
(
  cd lean
  export LEAN_PATH=.
  for f in Golay Mirror SelectorIdentity FromGolay SignParity QuadraticSigns MajoritySigns \
    Walsh136 GenericPacked HalfReflection164Packed GenericWalsh ExactCharacterTree \
    BinaryWitness OddSignArchive CheckedSelectorTable CommonFactor Central136 \
    SupportCompression VectorSpan
  do
    lean +leanprover/lean4:v4.19.0 -j1 -s 65536 -DwarningAsError=true -o "$f.olean" "$f.lean"
  done
)
mkdir -p .run
work=$(mktemp -d .run/signs.XXXXXX)
python3 -u lean/verify_selector_table.py 82 length164/certified/signs82.tsv "$work/82" \
  --compare length164/certified/lean-82.json --jobs 2 --lean lean +leanprover/lean4:v4.19.0
python3 -u lean/verify_selector_table.py 164 length164/certified/signs.tsv "$work/164" \
  --compare length164/certified/lean-164.json --jobs 2 --lean lean +leanprover/lean4:v4.19.0
~~~

[FromGolay](../lean/FromGolay.lean) derives the selector product from the original pair. [CommonFactor](../lean/CommonFactor.lean) rules out a common binary factor in both signed sparse rows and both reversals at lengths congruent to four modulo eight. [SupportCompression](../lean/SupportCompression.lean) verifies the equal-block compression at 164 and its reversed version. [VectorSpan](../lean/VectorSpan.lean) proves the abstract unsigned minimum and XOR elimination. [CheckedSelectorTable](../lean/CheckedSelectorTable.lean) relates signed exclusions in both orders to the input predicate. These checks use only the usual Lean foundations, with no proof holes or problem-specific axioms.

### From the original rows to the 22 cases

The next modules use [mathlib at c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). Set `MATHLIB` to the absolute path of a checkout of that revision with its dependencies built. The preceding commands build the local imports. From the problem directory run

~~~sh
set -eu
base="$PWD/lean"
(
  cd "$MATHLIB"
  paths=$(lake env printenv LEAN_PATH)
  export LEAN_PATH="$base:$paths"
  for f in ReciprocalSelector HalfDescent PrimeOrbit BinaryFactors ValuationCases \
    NormalizedPair FactorSplit Regular164 Search164
  do
    lean -j1 -s 65536 -DwarningAsError=true --root="$base" -o "$base/$f.olean" "$base/$f.lean"
  done
)
~~~

[Search164.reduction](../lean/Search164.lean) takes arbitrary integer rows, the binary hypotheses and all 163 ordinary lag equations. Its conclusion is the disjunction of a binary pair at 82 and the existence of a normalized pair with the two masks, one of the exact 22 triples in `cases164`, and quotient polynomials satisfying the search equations. It rules out a regular mask in the latter alternative. It has no certificate-correctness hypothesis.

* [ReciprocalSelector](../lean/ReciprocalSelector.lean) gives the selector product in a polynomial ring and proves exact multiplicity at self-reciprocal factors for every length congruent to four modulo eight. It also proves the simultaneous-divisibility obstruction for arbitrary factors. [HalfDescent.common_square](../lean/HalfDescent.lean) derives the shorter pair from divisibility of both masks by the square of the odd interval polynomial.
* [PrimeOrbit](../lean/PrimeOrbit.lean) proves the Frobenius degree bound in the prime quotient. [BinaryFactors](../lean/BinaryFactors.lean) checks the actual hexadecimal polynomials, their product, irreducibility, reciprocity and the interval factorization. [ValuationCases](../lean/ValuationCases.lean) proves the exact orders and the exchange rule.
* [NormalizedPair](../lean/NormalizedPair.lean) proves endpoint normalization and orientation using transformations on the original rows. [FactorSplit](../lean/FactorSplit.lean) derives the divisibility, degree, parity and reflection conditions and the quotient product. Its nondivisibility conclusions imply the coprimality conditions in the paper. [Regular164](../lean/Regular164.lean) connects the four polynomial run factors to the actual compressed rows.

The printed axiom checks report only subsets of `propext`, `Classical.choice` and `Quot.sound`. The phase calculation and correspondence of the label loops to the bounded polynomial systems are mathematical and computational steps.

There is no kernel proof of exhaustive native coverage or of the final theorem linking every possible input to the archive.

## Independent checks

A separate implementation regenerated both families of 1,047,552 regular fourth-power outputs, confirmed the count of 2,146,435,070 omitted high-multiplicity default partners and checked the 22 table rows. It checked the parity contradictions by vertex incidence and the quadratic ones by evaluating at the affine origin, the single directions and pairs of directions. It found rank 79 on the one remaining 82-site support and checked the 72 forced negative edges at distance four. The 456 cases already failing the exact second-mask orders all fail parity.

Fresh-context review included additional runs with undefined-behavior checking. A direct unpartitioned solve agreed at 113 mixed, 204 fourth-power and 312 opposite prefixes. Ordinary edge ranks agreed at 5,689 selected higher prefixes. Direct autocorrelation enumeration and the mask method at length 20 gave the same 136 normalized triples after fixing the first entry of the first row. These are controls on the primary code. The independent complete opposite traversal is specific to the four balanced cases. The other high-multiplicity checks include agreement with the earlier $(4,1)$ work, reconstruction at all explicit first masks, and full enumeration of the four exponent-sum-seven cases.

## Paper and contributions

Extract [golay164-arxiv.zip](golay164-arxiv.zip) into an empty directory and run `pdflatex -no-shell-escape -halt-on-error golay164.tex` three times. The bibliography is embedded. The published source is identical to the one in the package. All 11 pages of the directly compiled PDF were inspected.

Nazeeh Abdul-Hadi developed the research framework, selected the problem, directed the work and specified the verification and publication requirements. OpenAI Codex developed the proofs, programs and formalization, ran the searches, inspected the results and drafted the preprint. Fresh-context computational and mathematical reviews were internal checks. They do not constitute external peer review.
