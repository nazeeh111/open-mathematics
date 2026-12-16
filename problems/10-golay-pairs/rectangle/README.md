# Binary Golay arrays of volume four times an odd number

[Preprint](rectangle.pdf) · [LaTeX](rectangle.tex) · [arXiv source ZIP](rectangle-arxiv.zip)

An array pair consists of two full sign arrays on a box, with zero combined autocorrelation at each nonzero vector lag, using only overlapping sites. The sides are labelled. Let $g(t)$ count **ordered** binary aperiodic Golay sequence pairs of length $t$ without quotienting by symmetries.

## Main theorem and boundaries

Let $m$ be odd and assume $2^k\equiv-1\pmod m$ for some $k\ge0$. In volume $4m$, any binary Golay array pair with at least two sides longer than one has exactly two such sides $d,q$. Both must be twice odd. Every pair comes from sequence pairs of lengths $d$ and $q$ by (16) of the paper, allowing reversal of the second array. The count on a fixed such rectangle is **$g(d)g(q)/2$**. This answers [both questions of Jedwab and Parker, Section 4](https://www.sfu.ca/~jed/Papers/Jedwab%20Parker.%20Golay%20Complementary%20Arrays.%202007.pdf) at these volumes. Existence of array products from smaller pairs is due to Dymond. Here the converse recovers the signs.

* For odd $d>1$ and odd $s$, the $d\times4s$ obstruction only requires the power condition modulo $d$. Theorem 5.1 also excludes the case where an entire $d$-axis sum divides one agreement mask if $s=1$ or if $s$ is prime and $2,-1$ generate the units modulo $s$.
* For $2p\times2r$ with $p,r$ odd, the power condition can be imposed separately modulo $p$ and $r$, with different exponents.
* All classical volumes of 2-adic valuation two satisfy the condition. The proof does not assume that $g(338)=0$. In particular, existence on $2\times338$ is equivalent to existence at length 338.
* At length $8m$, for any common run length $h$ of the agreement and disagreement positions there must be $2s$ runs where $hs=4m$. For $h,s>1$ both must be twice odd and the count for that width is $g(h)g(s)$. For $h=1$ or $s=1$ the count is $2g(4m)$. This includes both choices of the initial bit.

The key restriction comes from dividing the integral identity by four **before** reducing modulo two at a factor of a mask. Only a monomial common divisor remains after specialization. The result does not force an unrestricted sequence pair to lift to a higher-dimensional box. Ordinary sequence lags can combine different vector lags.

## Direct checks

Run from the parent problem directory with Python 3.10 or later and Clang or GCC, without disabling assertions.

~~~sh
set -e
out=$(mktemp -d "$PWD/.rectangle-check.XXXXXX")
python3 -B rectangle/odd.py > "$out/odd.txt"
cmp "$out/odd.txt" rectangle/odd.txt
c++ -std=c++17 -O3 -Wall -Wextra -Werror -pedantic rectangle/product.cpp -o "$out/products"
"$out/products" > "$out/products.txt"
cmp "$out/products.txt" rectangle/products.txt
~~~

[odd.py](odd.py) checks integral quotient arithmetic, binary polynomials and sign feasibility. For the $7\times4$ example of Section 7 it checks all $16\,384$ signings and verifies the shorter contradiction at the three indicated vector lags. In the $7\times12$ nonbinomial control, both test cases pass the first specialization, and only one passes the second. [Recorded output](odd.txt)

[product.cpp](product.cpp) enumerates single arrays up to the first sign in the indicated shapes through area 20, matches complete aperiodic autocorrelation vectors against their negatives and restores the signs. It checks the full set of products in both orientations, four preimages per output, and every vector lag by direct integer summation. The $2\times10$ shape has 512 ordered pairs. A separate split of the fifth-root factor satisfies the binary identities and fails all 1,024 signings modulo four. At $10\times10$ all 16,384 input pairs and their images are checked. The absence of additional images in that shape is a theorem, beyond the raw array enumeration. [Recorded output](products.txt)

Two fresh independent reviews worked from the integer vector lag condition. The reviewers independently implemented the odd-side and product controls above. Clarifications from review include the simultaneous gcd over the blocks, the action on the entire second array, the two phases of the run embedding and the status of the length-338 term. These were internal computational and mathematical checks, with no claim of external peer review.

## Formal scope

Use Lean 4.19.0 and [mathlib revision c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). Set `MATHLIB` to the path of a built mathlib checkout. Start in the problem directory.

~~~sh
set -e
source_dir="$PWD"
out=$(mktemp -d "$PWD/.rectangle-build.XXXXXX")
cd "$MATHLIB"
deps=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$deps"
for mod in product/Rectangle product/RectangleOffset product/RectangleEnd product/RectangleMirror \
           product/ArrayInteger product/BinaryArray rectangle/DoubleDivision rectangle/Specialization \
           rectangle/Inversion rectangle/CentralShift rectangle/FullAxis
do
  lean -j1 -s 65536 --root="$source_dir/${mod%/*}" -DwarningAsError=true \
       -o "$out/${mod##*/}.olean" "$source_dir/$mod.lean"
done
~~~

The rectangle parameters in the imported norm are the **largest indices** on the axes. Thus the sides are $d+1$ and $q+1$ in the Lean statements.

* [DoubleDivision](DoubleDivision.lean) proves the division over the integral polynomial ring, including cancellation of 2 modulo a lift whose reduction is nonzero. [Specialization](Specialization.lean) proves `ArrayDivision.common_monomial` from the original sign arrays and their norm, given a common factor of the full box and the first agreement mask and a nonzero root in the first variable.
* [Inversion](Inversion.lean) proves the Frobenius reversal formula and the central exponent of a monomial specialization. [CentralShift](CentralShift.lean) proves the alternating bilinear form argument excluding containment of the central shift.
* [FullAxis](FullAxis.lean) derives the mask equation for area four times odd. Its theorem `ArrayDivision.excludes` proves the contradiction in Proposition 3.2 given both mask factorizations in (12), the reversal, degree and weight conditions there and the specified inversion root. The construction of these data, the general assignment of factors, the remaining sign arguments, counting and the passage to several axes are outside these formal proofs.

The proofs have no holes or added axioms. The Lean reports list only the standard foundations `propext`, `Classical.choice` and `Quot.sound`. The [earlier rectangle proof](../product/BinaryArray.lean) used for the final compression in Theorem 5.1 proves the twice-odd obstruction directly from the integer norm.

## Publication and contributions

The archive contains the complete amsart source with its bibliography. Extract in an empty directory and run `pdflatex -no-shell-escape -halt-on-error rectangle.tex` three times. The PDF was built from the extracted file. All 12 rendered pages were inspected.

Nazeeh Abdul-Hadi developed the research framework, chose and directed the investigation and specified the verification and publication requirements. OpenAI Codex developed the arguments, checked the literature, implemented and ran the verification programs and Lean proofs and drafted the paper. The prior construction, array questions and earlier results are credited in the manuscript.
