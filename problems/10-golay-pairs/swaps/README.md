# One reflected change in the agreement set of a modular Golay pair

[Paper](swaps.pdf) · [LaTeX](swaps.tex) · [Self-contained arXiv source](swaps-arxiv.zip) · [Problem](../README.md)

Let $n=2p$ with $p>1$. Call a pair $M$-modular if each nonzero ordinary lag sum is divisible by $M$. These are the results for changing a **single** site $i$ to its reflection $2p-1-i$ in one of two prescribed agreement sets.

| Starting set | Exactly complementary lengths | Additional possibilities at modulus 32 |
| --- | --- | --- |
| First $p$ sites | 4, 10, 26 | For $p=8l+5$ with $l\ge2$, move the last site across the middle. |
| Even sites | 4, 10 | None |

In either problem divisibility by 64 forces ordinary complementarity. This does not bound the number of changes in an arbitrary mask. The signed reduction uses two parts of the agreement set. The two colors can be interchanged, and each sign assignment determines the two ordered binary rows.

At odd half-length a change of the first set can pass modulus 8 only at distances $1,3,11$. At distance 11 the first case passing modulus 16 has $p=509$. At even half-length, arbitrarily large odd distances occur at modulus 8. Only $p=2$ and $(p,d)=(26,13)$ survive modulus 16. In the latter case all 32 ordered pairs have combined lag sum $-16$ at lag eight. Theorems 1.1–1.3 and 8.1 give precise conditions and counts.

The classical one-gap theorem for exact cancellation is due to Eliahou, Kervaire and Saffari, [Theorem 4.8](https://doi.org/10.1016/0196-8858(91)90014-A). See [Jedwab and Parker, Section 5](https://www.sfu.ca/~jed/Papers/Jedwab%20Parker.%20Golay%20Barker.%202009.pdf). The modulus-32 construction and its lag formula at length $16l+10$ are due to [Eliahou and Kervaire, Section 3.2.3](https://morfismos.cinvestav.mx/sites/default/files/Upload/vol07-n2-2.pdf). The paper proves the converse for this fixed agreement set. It also develops and extends the [earlier period bound](../single-swap.md), the [unit displacement calculation](../near-interval.md) and the [centered alternating calculation](../near-alternating.md).

## Replay

From this directory use Python 3.10 or newer with ordinary assertions enabled and Clang or GCC with a 64-bit unsigned long long. No solver or nonstandard Python package is used.

~~~sh
set -eu
python3 -B check.py
python3 -B counts.py
python3 -B ordinary.py
python3 -B even.py
python3 -B forward.py
work=$(mktemp -d)
cc -std=c11 -O3 -Wall -Wextra -Werror enumerate52.c -o "$work/enumerate52"
"$work/enumerate52" > "$work/length52.txt"
cmp length52.txt "$work/length52.txt"
~~~

- [check.py](check.py) recomputes the finite displacement test, verifies the two repeating words, and solves the necessary affine tests after comparing three pairs of products. At width 12 the first repetition is $R_2=R_1$, and at width 44 it is $R_{26}=R_2$. Every closing system is inconsistent. The small cases, signed witnesses, formula and control counts are checked separately.
- [counts.py](counts.py) removes the comparisons and tracks dimensions lost at every projection. This distinguishes necessity at modulus 32 from the full count at modulus 16.
- [ordinary.py](ordinary.py) independently constructs ordinary lag equations from the two rows. It propagates sets of solutions represented by a point and a vector space. It checks the initial, transition and closing equations directly through 59 copies of the repeating word. At width 44 it finds exactly $k=11,25,35,49,59$ up to this cutoff at modulus 16.
- [even.py](even.py) constructs the affine system from the reversed equation (28). It tests the 44 or 30 selected coefficients of Table 2, the small parameters, and the extra 19 coefficients at $r=6$. It also solves the color and sign equations from ordinary lags for every even half-length through 86, expanding every surviving assignment.
- [forward.py](forward.py) reads the offsets directly from the manuscript. It forms the polynomials before reversal, computes the columns by ordinary division, and tests the resulting sums. It independently counts contributions to the nineteen-coefficient sum.
- [enumerate52.c](enumerate52.c) uses only the prescribed mask and the original binary rows. With agreement signs fixed positive, it tests all $2^{26}$ choices at disagreement sites modulo eight. It then restores all $2^{26}$ choices of signs on reflected pairs for each of the two surviving representatives. The [output](length52.txt) lists the 32 ordered pairs as bit masks with bit $i$ indicating a negative sign at position $i$. The run checks every lag for all survivors.

## Lean 4

From the same directory with Lean 4.19.0 on the path, run

~~~sh
python3 -B verify_lean.py --out "$(mktemp -d)"
~~~

To specify an Elan toolchain, append `--lean lean +leanprover/lean4:v4.19.0`. These files import only the Lean standard library and one another. The full check takes appreciably longer than verifying the source digests. With `--generate-only` the command writes and compares sources without running Lean.

[MoveBounds.lean](MoveBounds.lean) checks the short list of residues and the inequalities in Section 3. [Transfer.lean](Transfer.lean) verifies XOR implications and an induction excluding paths of any length in a finite collection of affine relations. For each of the six comparisons [certify.py](certify.py) emits the relation at the boundary, its successors, the transition and two closure tests. Each generated proposition supplies a specific sum for every required implication or contradiction. Only the forward implication is needed for the obstruction.

[even_certify.py](even_certify.py) uses the same addition theorem to produce 32 contradictions. It covers $r=32,33$, the 29 small parameters other than six, and $r=6,m=3$. The generated `indices.json` gives the actual zero-based coefficient lists used in (28). [verify_lean.py](verify_lean.py) compares the SHA-256 of all nine sources to [the checked source hashes](lean-sources.json) before building. The Lean kernel checked all nine modules. Printed dependencies were limited to `propext`, `Quot.sound` and `Classical.choice`. No proof holes, native decision procedures or problem-specific axioms were used.

The derivation of the matrices from the binary predicates, the polynomial arguments, the uniformity outside the finite calculations, the counts and the exceptional sign search are external to Lean. The formal proofs do not by themselves establish the unrestricted length conjecture.

## Publication and review

Extract the single-file ZIP in an empty directory and run `pdflatex -no-shell-escape -halt-on-error swaps.tex` three times. The source includes its bibliography. The PDF was built from this package and each page was inspected.

Nazeeh Abdul-Hadi developed the research framework, directed the investigation and specified the verification and publication requirements. OpenAI Codex derived the arguments, implemented and checked the computations and Lean proofs, audited the sources and drafted the paper. Independent fresh-context reviews covered the odd and even half-lengths, the finite recurrence and the counts. The even-case review supplied the one-sided test at $r=6$ and the separate direct enumeration. These are internal checks. No external peer review or arXiv submission is claimed.
