# Binary aperiodic Golay pairs at lengths 212 and 244

[Paper](fourprime.pdf) · [LaTeX](fourprime.tex) · [Self-contained arXiv source](fourprime-arxiv.zip) · [Records](certified/)

**Neither length admits a pair.** Write $L_d$ for the sum of the ordinary autocorrelations of two sign rows at lag $d$. At each of these lengths exactly 512 ordered pairs have $64\mid L_d$ at every positive lag. None has $128\mid L_d$ at every positive lag. An ordinary Golay pair would meet both conditions. The first unsettled candidate in the length conjecture is still 170.

## The reduction

Compare the two rows directly for the mask $S$ and after reversing the second row for $T$. A regular mask has constant runs of equal lengths. Its signed rows descend to half the length. For $n=4p$ with $p\equiv1\pmod4$ prime and 2 primitive modulo $p$, the remaining case has one possible form after normalizing and ordering the masks. Add the word $1100$ repeated $p$ times to four copies of a nonzero binary palindrome of length $p$ beginning with zero. Addition is modulo two. This leaves $2^{(p-1)/2}-1$ first masks, with a linear system for each second mask.

| Length | First masks tested per traversal | First masks with a partner | Ordered mask pairs | Rejected by sign parity | Remaining reduced lag at 4 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 212 | 67,108,863 | 85 | 666 | 665 | −96 |
| 244 | 1,073,741,823 | 102 | 42,144 | 42,143 | −112 |

The signed reduction divides $L_d$ by four. Thus the last column means $L_4=-384$ and $-448$, respectively. The [uniform signing theorem](fourprime.pdf) gives the full profile for the last pattern at **every** $p=4q+1$, $q\ge1$, including composite $p$. Exactly eight ordered sign pairs for those fixed masks pass modulus 16, all pass modulus 32, and $L_{4j}=32(-1)^j(q-j)$ for $1\le j<q$. The other positive lags vanish. The pattern gives an ordinary pair just at $q=1$.

The ordinary-lag traversal at 164 required special care. The order of 2 modulo 41 is 20. The first-mask form by itself gives **694** outputs on 140 first masks. Imposing the extra second-mask factor in the first two traversals gives **631** on 82 first masks. The 63 omitted here include two which pass sign parity. The full counts and lag tests at 164 use the earlier [complete exclusion](../length164/reproduction.md), including all 2,635 records. The 631 entries in this directory are only a comparison.

## Sharp lag tests

At length 164 assume all positive-lag sums are divisible by 32. Testing the following fifteen lags for divisibility by 64 always detects a failure, and no smaller fixed subset works.

$$
\{2,4,6,8,12,14,16,20,28,32,34,40,56,68,74\}.
$$

At length 82 the corresponding minimum after imposing modulus 16 is ten lags. Delete $8,32,40,56,68$ from the displayed set. These are tests of individual lags. For additive tests on the next digit the answer differs. At 82 one sum over thirteen lags suffices and thirteen is minimal. At 164 two sums suffice and one cannot work even on the regular pairs. [Explicit lower-bound examples](certified/necessity.json) use actual sign rows and need no completeness claim about the searches.

## Replay from a checkout

Start in the problem directory, one level above this file. Use Python 3.10 or later without optimized mode. The inputs include the earlier records at [82](../length164/certified/82/), [106](../certificates/106-selectors.tsv), [122](../certificates/122-selectors.tsv) and [164](../length164/certified/signs.tsv). No extra Python packages are needed.

~~~sh
set -e
for tool in ordinary check_short replay check41 progressions sign_family realizations modular weighted necessity folded_digits dependence
do
  python3 -Bu "fourprime/$tool.py"
done
~~~

* [replay.py](replay.py) checks successive interval bounds, histograms, source hashes, outputs and the agreement of the two parameterizations in each `passes-p.json.gz`. It reconstructs each full mask pair, solves the ordinary binary equation again at each productive first mask and checks the lag certificates. [ordinary.py](ordinary.py) checks a third complete transcript against the first, including the separate comparison at 164 in [check41.py](check41.py).
* Each `signs-n.tsv` records a label, the two masks in hexadecimal with site zero the low bit, and the sign obstruction. At $4p$ the first field is $p$, at $2p$ it is a fold seed. Read the line with the same number in `lags-n.jsonl` using [the lag checker](../length164/lag_certificates.py). The methods are inconsistent parity, inconsistent second digit of the edge count, and an integer obstruction after solving the sign equations. In the last case the archive can name a forced bad lag directly.
* [check_short.py](check_short.py) replays the shorter fold transcripts and their signs, and checks the correspondence between the four Lean receipts and the archived input bytes. It does not compile any Lean proof.
* [progressions.py](progressions.py) and [sign_family.py](sign_family.py) check the pattern and the cleared Laurent identities. [realizations.py](realizations.py) constructs the shorter pairs of Eliahou and Kervaire and the regular lifts directly, separately from both searches. [modular.py](modular.py) counts the assignments at successive powers of two and checks all ordinary lags of the reconstructed rows after the quadratic reductions.
* [weighted.py](weighted.py) checks the weighted tests and their ranks. [necessity.py](necessity.py) verifies the sharpness examples. [folded_digits.py](folded_digits.py) recomputes the digit spaces and bounds by an independent method. [dependence.py](dependence.py) tests for shorter odd dependencies.

### Recompute every native interval

The previous commands check the records. Repeating the searches below also checks coverage of labels that produced no row. Use Clang or GCC with unsigned 128-bit integer support. Each of the three larger traversals covers 277 consecutive intervals across the seven primes. The full runs can take hours. The work folders resume with the same executables. Use a fresh work folder after changing a program or compiler options.

~~~sh
set -eu
mkdir -p .run
work=$(mktemp -d "$PWD/.run/fourprime.XXXXXX")
for prog in solve factor incidence
do
  c++ -std=c++17 -O3 "fourprime/$prog.cpp" -o "$work/$prog.bin"
done
c++ -std=c++17 -O3 folded_cyclic.cpp -o "$work/fold.bin"
for prog in solve factor
do
  python3 -Bu fourprime/scan.py "$prog" "$work/$prog.bin" "$work/$prog" 5 13 29 37 41 53 61 --jobs 2
done
python3 -Bu fourprime/replay.py --raw "$work"
python3 -Bu fourprime/ordinary.py --raw "$work/edges" --binary "$work/incidence.bin" --jobs 2
python3 -Bu fourprime/short.py "$work/fold.bin" "$work/short" --jobs 2
python3 -Bu fourprime/check_short.py --raw "$work/short"
python3 -Bu fourprime/modular.py --binary "$work/fold.bin"
~~~

[solve.cpp](solve.cpp) works with two halves. [factor.cpp](factor.cpp) indexes the quotients by the forced gcds. [incidence.cpp](incidence.cpp) forms the system from the parity of same-color incidences at ordinary distances, without the extra factor constraint. The two main programs agree as sets of ordered outputs. The incidence traversal agrees on the primitive-root cases and includes the additional 63 at 164. Rebuilt executables may have different hashes. The raw comparisons check the interval outputs. For a fresh traversal of the separate 82 and 164 searches follow [the earlier commands](../length164/reproduction.md).

## Lean 4 scope and build

Use Lean 4.19.0 from the problem directory. The first part needs the Lean distribution only. Build the modules below on a clean checkout.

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
(
  cd fourprime
  export LEAN_PATH=".:../lean"
  for f in LagNecessity NoSingleTest
  do
    lean +leanprover/lean4:v4.19.0 -j1 -s 65536 -DwarningAsError=true -o "$f.olean" "$f.lean"
  done
)
for n in 106 122 212 244
do
  python3 -u lean/verify_selector_table.py "$n" "fourprime/certified/signs-$n.tsv" "$work/$n" \
    --compare "fourprime/certified/lean-$n.json" --jobs 2 --lean lean +leanprover/lean4:v4.19.0
done
~~~

[CheckedSelectorTable](../lean/CheckedSelectorTable.lean) connects the parsed tables to the original predicate in both mask orders. The driver checks the bytes of each fragment, their concatenation and the proof receipts. There are 102, 134, 666 and 42,144 rows, respectively. [LagNecessity](LagNecessity.lean) verifies the original lags of the examples and derives the two minimum-cardinality lower bounds directly. [NoSingleTest](NoSingleTest.lean) checks the five regular examples and the resulting obstruction to a single additive test.

For the following part set `MATHLIB` to a built checkout at [revision c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). The preceding local imports must already be built.

~~~sh
set -eu
base="$PWD/lean"
extra="$PWD/fourprime"
(
  cd "$MATHLIB"
  paths=$(lake env printenv LEAN_PATH)
  export LEAN_PATH="$extra:$base:$paths"
  for f in ReciprocalSelector HalfDescent PrimeOrbit BinaryFactors ValuationCases \
    NormalizedPair FactorSplit Regular164 Search164
  do
    lean -j1 -s 65536 -DwarningAsError=true --root="$base" -o "$base/$f.olean" "$base/$f.lean"
  done
  for f in PrimeOrders RunDescent QuarterMask PrimeReduction FamilyCleared FamilyEvaluation
  do
    lean -j1 -s 65536 -DwarningAsError=true --root="$extra" -o "$extra/$f.olean" "$extra/$f.lean"
  done
)
~~~

[PrimeReduction](PrimeReduction.lean) proves the reduction to a half-length binary pair or the specified normalized quotient systems from the original sequences at 212 and 244. It uses [PrimeOrders](PrimeOrders.lean), [RunDescent](RunDescent.lean) and [QuarterMask](QuarterMask.lean). [FamilyCleared](FamilyCleared.lean) and [FamilyEvaluation](FamilyEvaluation.lean) check the polynomial identities in the uniform family.

The Lean proofs contain no holes or additional axioms. The axiom reports use only standard foundations. The native exhaustive coverage, the link from all polynomial solutions to the enumerated labels, the general parity rank argument, modular counts and upper bounds for the lag tests are outside the kernel. This is a computer-assisted proof with formalized components.

## Independent checks, paper and roles

An independent reviewer derived the ordinary-edge method, rechecked the entire 212 domain and checked 1,121,574 selected labels at 244, including every productive first mask. The resulting ordinary-edge implementation subsequently ran over the full domain for all seven primes. A fresh review of the lag tests independently recovered the digit images and sharp bounds. It also identified a normalization issue. Alternating both rows negates the odd-lag sums and leaves the tested binary digit unchanged. The preprint uses that distinction.

Unpack the source ZIP in an empty directory. Run `pdflatex -no-shell-escape -halt-on-error fourprime.tex` three times. The archive contains the complete amsart source and embedded references. The PDF was compiled directly from it, with all 19 pages inspected.

Nazeeh Abdul-Hadi developed the research framework, selected and directed the investigation and specified the proof, verification and publication requirements. OpenAI Codex developed the arguments, implemented and ran the programs and formal proofs, checked the literature and drafted the preprint. The independent reviews were internal checks. No external peer review or absolute priority is claimed.
