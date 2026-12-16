# Matrix rank and sparse factorizations of binary Golay pairs modulo three

[Preprint](modthree.pdf) · [Source](modthree.tex) · [arXiv package](modthree-arxiv.zip) · [Source review](../status-2026-12-16.md)

Normalize both first signs to one. Let $s$ count the nonzero terms after reducing the unique [rational rotation list](../rotations/) modulo three. For every $0\le l\le9$, the lengths possible with $s\le l$ are exactly $2^a10^b26^c$ with $a+4b+9c\le l$. In particular **length 170 requires at least eleven active parameters**. Arbitrarily many parameters are allowed in the extension where the delays split into blocks of at most nine with a direct sum of their sets of subset sums.

The rank theorem gives an independent inverse product test. Strip the last rotation and arrange the two-by-two coefficient matrices on any ordered additive tiling of the interval. Rank at most three in any characteristic other than two forces rank two and a unique product on the specified sets. This recovers shorter binary pairs. The test uses the signed matrices, and the counting formula uses array supports before the removal of gaps.

## Reproduction

Use Python 3.10 or later with assertions enabled, and C++17 with unsigned 128-bit integers. Run from this directory.

```sh
set -e
python3 -B verify.py
work=$(mktemp -d)
python3 -B verify.py --rerun "$work/search"
python3 -B audit/controls.py "$work/search/paths"
python3 -B audit/rank.py
c++ -std=c++17 -O3 -Wall -Wextra audit/lags.cpp -o "$work/lags"
"$work/lags" records/independent.txt > "$work/lags.txt"
cmp records/lags.txt "$work/lags.txt"
```

The first command checks the numerical list, record structure, matching counters, every assignment, the endpoint cuts at 272 and every final lag obstruction. The full rerun additionally rebuilds both searches, repeats all 35 groups and compares every result after sorting. The saved tables alone do not prove exhaustion.

* [paths.cpp](paths.cpp) chooses nondecreasing delays, tests unique subset sums and eliminates binary linear conditions on edges and signs. It tests the remaining orders using parallel signed sums modulo three.
* [independent.cpp](independent.cpp) chooses the largest delay first. It counts actual subsets, starts with the path signs of the positive rotations, and solves for the interior signs for each permutation. Its last test sums the signs as integers over both halves of the interval.
* [terminal.py](terminal.py) reconstructs the binary rows using coefficient sets and checks their ordinary correlations. [audit/lags.cpp](audit/lags.cpp) multiplies the matrices in the opposite direction and computes the signed products by direct loops.
* [audit/controls.py](audit/controls.py) compares the modular tests against 30,188 short ordered matrices in 27 cases and uses actual binary inputs including a length-26 pair. [audit/rank.py](audit/rank.py) checks 4,808 representative and ordered tiling combinations. The 756 accepted cases have rank two over the rationals and modulo 3, 5 and 13. Eight other cases genuinely drop from rank eight to seven modulo five. A length-200 product tests multiple blocks with repeated subset sums.

Both traversals considered 4,844,531 multisets and 158,995,709 choices of exterior delays. They agree on 10,466,755 distinct surviving orders before testing all signs and on each of the 12,262 surviving modular assignments. Every one of the 98,096 presentations after restoring orientation and signs fails an ordinary lag. The nonempty cases are

| Length | Active parameters | Assignments | Presentations | Largest first failing lag |
|---:|---:|---:|---:|---:|
|26|7|16|128|2|
|52|8|150|1,200|4|
|104|9|1,344|10,752|8|
|272|9|10,752|86,016|16|

At 272 all assignments also give an endpoint cut, forcing the [excluded length 136](../paper.pdf). At 170, among 685,083 multisets and 20,916,674 exterior choices there are 432,790 labeled orders and 91,997 distinct orders left by the affine test. No assignment passes. The remaining cases at 170 have odd $s\ge11$.

## Record format

The two tables [paths.txt](records/paths.txt) and [independent.txt](records/independent.txt) are sorted by parameter count and length. Each `hit` contains the smaller and larger exterior delays, the ordered interior delays and the integer giving the linear term, with the low bit for the first interior position. The common prefix of an `end` line gives the length, parameter count, number of delay multisets and number of exterior choices.

* The first table continues with the singleton test count, consistent binary systems, systems admitting at least one order, labeled orders, distinct orders and modular assignments.
* The second continues with the count after testing sites with two subsets, singleton test count, systems admitting an order, labeled orders, distinct orders, sign trials, modular assignments, distinct winning orders and assignments before sorting labels of repeated values.
* [lags.txt](records/lags.txt) lists parameter count, length, first failing positive lag, half its signed combined sum and multiplicity. All sums are ordinary and unwrapped.

## Lean 4 scope

Use Lean 4.19.0 and [the tested Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). With the compiled Mathlib dependencies already on `LEAN_PATH`, run

```sh
set -e
export LEAN_PATH=".:../lean:../rotations:$LEAN_PATH"
(cd ../lean && for f in Golay Mirror
do
  lean -j1 -DwarningAsError=true -o "$f.olean" "$f.lean"
done)
(cd ../rotations && for f in Gate Decomposition BinaryChain
do
  lean -j1 -s 65536 -DwarningAsError=true -o "$f.olean" "$f.lean"
done)
for f in Residue Word Count ReducedChain Inert PrimeTest Coverage
do
  lean -j1 -s 65536 -DwarningAsError=true -o "$f.olean" "$f.lean"
done
```

[ReducedChain](ReducedChain.lean) proves existence, uniqueness and the bound and residue for $s$. [PrimeTest](PrimeTest.lean) proves the prime obstruction of Eliahou, Kervaire and Saffari from the binary lag equations using tail sums. [Coverage](Coverage.lean) combines these with the mirror rule and kernel computation. Its theorem `RationalGolay.Three.from_lags` returns membership in the list of fourteen earlier lengths, the list of classical lengths with cost at most $s$, or the 35 explicit search cases when $s\le9$. The printed axioms are `propext`, `Classical.choice` and `Quot.sound`. The prior exclusions, identification of classical costs, structural arguments, native traversals and terminal lag checks are outside this theorem.

## Publication and credit

Extract the archive in an empty directory and run `pdflatex -no-shell-escape -halt-on-error modthree.tex` three times. The full bibliography is in the source.

Nazeeh Abdul-Hadi developed the research framework, directed the investigation and set the verification and publication criteria. OpenAI Codex developed the proofs, formalization and programs and prepared the manuscript. Independent Codex reviews supplied the second traversal and the structural and lag controls. One review caught the original omission of length 296. The corrected numerical list is generated in Python and checked in Lean.
