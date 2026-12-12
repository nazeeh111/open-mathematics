# Products and odd sides of binary Golay arrays

[Preprint](product.pdf) · [Source](product.tex) · [Self-contained arXiv ZIP](product-arxiv.zip)

A binary Golay pair has two rows of signs. Its ordinary autocorrelation sums vanish at each positive lag separately. Write $S$ for the agreement mask and $T$ for the mask obtained by reversing the second row before comparing. All lengths below count entries, including any zeros in a mask.

## What is proved

* In Theorem 1.1 let $L,M$ each be twice an odd integer and put $n=LM$. Suppose $S$ consists of $M$ copies of a length-$L$ block $A$. If $A$ and $1+x+\cdots+x^{L-1}$ are coprime over the binary field, **the actual signs come from binary Golay pairs of lengths $L$ and $M$**. Equivalently, $T$ is constant within every such block. Lemma 3.1 proves this equivalence under the repetition hypothesis. Theorem 1.1 gives the construction in both directions. There are $g(L)g(M)/4$ ordered pairs of this kind, where $g(t)$ counts ordered binary pairs without symmetry identifications.
* Theorem 6.1 answers [Jedwab and Parker's second question in Section 4](https://www.sfu.ca/~jed/Papers/Jedwab%20Parker.%20Golay%20Complementary%20Arrays.%202007.pdf) for volumes congruent to two modulo four. A binary Golay array pair of that volume has at most one side longer than one. This leaves the question for volumes divisible by four open.
* At length $4m$ with $m$ odd, the only possible equal run sizes of $S$ are $1$ and $2m$. Both give binary Golay pairs of length $2m$ by the descent of Borwein and Ferguson. The restriction on the run sizes follows by putting their two signed rows in a rectangle.
* In Theorem 7.2, let $p$ be an odd prime for which $2$ and $-1$ generate the units modulo $p$. At $4pr$ with $r$ odd, if shifting $S$ by $2p$ fixes it, either $S$ alternates or the pair factors with $L=2p$ and $M=2r$. This includes the case $r=1$ at every such prime. No least counterexample to the binary length conjecture can meet this hypothesis. The known family is closed under multiplication and doubling.

The repeated-block hypothesis is a restriction. A cyclic shift here describes the mask only. The proof never infers ordinary complementarity from periodic cancellation. For example, ordinary differences in two coordinates can coincide upon substitution. Lemmas 4.1–4.3 show why this collision cannot hide an extra term in the binary sign relation for the products under consideration.

## Independent controls

From the problem directory run the following with Python 3.10 or later. No packages or input files are needed.

~~~sh
python3 product/check.py
~~~

At $(L,M)=(10,10)$, an independent parity system for all ordinary positive lags on 576 mask pairs leaves 65,536 sign assignments. Exact integer lag tests retain 4,096. The code reconstructs each binary pair, checks its actual two autocorrelations and compares this set with direct multiplication of all length-ten binary input pairs, including the sign choice. Every output has eight preimages. At lengths 4, 12 and 20, the inverse test also allows every mirror mask for $T$. The last ten tests use two-variable products with a large enough stride for the lag coordinates to remain distinct. Shapes of volume twice an odd number give the predicted exclusions and positive one-dimensional controls.

Three fresh-context reviews separately checked the product theorem, the array and counting arguments, and the correspondence of the formal statement to the original norm. Independent direct tests covered all the collision cases in the $10$ by $10$ construction and small boxes including $3$ by $3$ by $2$. These are internal checks. The infinite proofs do not depend on enumeration.

## Lean 4

* [BinaryArray.lean](BinaryArray.lean) proves `OddRectangle.no_rectangle` for all positive integers $c$ and all nonnegative integers $k$. Its inputs are arbitrary binary arrays, encoded by functions of two natural numbers, restricted to a $(2c+1)\times(4k+2)$ box. A true bit specifies $-1$. In [ArrayInteger.lean](ArrayInteger.lean) the width and height arguments to `norm` are the last indices. The integer polynomial identity multiplies each row polynomial by the reversal in both axes. Thus each coefficient is a separate vector lag. `raw_sign` checks the encoding and zero padding.
* [Rectangle.lean](Rectangle.lean), [RectangleOffset.lean](RectangleOffset.lean), [RectangleEnd.lean](RectangleEnd.lean) and [RectangleMirror.lean](RectangleMirror.lean) prove the binary product obstruction. The proof reduces at prime factors in the odd coordinate and checks both the height-two case and the general derivative argument. [ArrayInteger.lean](ArrayInteger.lean) and [BinaryArray.lean](BinaryArray.lean) derive the required equations from the integer identity. This gives a complete formal **rectangle** result. Combining several axes and applying the theorem to the runs are paper arguments.
* [Separation.lean](Separation.lean) proves the abstract two-sided recurrence in the inverse product argument. It assumes the stated endomorphism, finiteness and separation conditions. The derivation of these hypotheses for the polynomial spaces, the rest of the inverse theorem and the prime shift consequence are outside this formalization.

Use Lean 4.19.0 and mathlib [revision c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). With `MATHLIB` pointing to a built checkout, run these commands from the problem directory. Compiler products go into a separate writable directory.

~~~sh
set -e
source_dir="$PWD/product"
output=$(mktemp -d "$PWD/.product-build.XXXXXX")
cd "$MATHLIB"
deps=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$output:$deps"
for module in Separation Rectangle RectangleOffset RectangleEnd RectangleMirror ArrayInteger BinaryArray
do
  lean --root="$source_dir" -j1 -s 65536 -DwarningAsError=true \
    -o "$output/$module.olean" "$source_dir/$module.lean"
done
~~~

All seven files compiled with no proof holes or extra axioms. The kernel reports only standard foundations for `two_sided`, `offset_cases`, `impossible`, `no_masks`, `raw_sign` and `no_rectangle`. This does not establish the unrestricted Golay length conjecture.

## Paper and research roles

The source ZIP contains the complete `amsart` source and embedded bibliography. In an empty directory, extract the ZIP and run `pdflatex -no-shell-escape -halt-on-error product.tex` three times. The PDF was compiled directly from that archive, with all 11 pages inspected.

Nazeeh Abdul-Hadi developed the research framework, selected the question, directed the investigation and set the verification and publication requirements. OpenAI Codex developed these arguments, wrote and ran the programs and Lean proofs, and drafted the preprint. The prior constructions, regular descent and array questions are credited in the paper.
