# Short integral solutions of a Golay congruence and descent by ten

[Preprint](short.pdf) · [LaTeX](short.tex) · [Self-contained arXiv package](short-arxiv.zip)

Let $(X,Y)$ be a binary Golay pair of length $n$. For an odd divisor $d>1$ of $n$, consider any integral Laurent polynomials $A,B$ satisfying

$$
d\mid XB-YA
$$

coefficient by coefficient. The energy is the sum of the squares of all coefficients of $A$ and $B$. There is no restriction on the positions of their nonzero terms.

**The first possible positive even energy, $2d$, occurs exactly when the given pair has an integral factor of norm $2d$.** In this case both factor rows have signs on precisely the same $d$ sites. All such columns are obtained from a single one by common shifts, sign and passage to $(-B(z^{-1}),A(z^{-1}))$. The least odd energy is exactly $d^2$.

* At length $2^a d$, $1\le a\le3$, a sequence of $a$ symmetry tests decides whether energy $2d$ occurs. Section 5 gives the construction.
* For $d=5$, energy ten forces a binary Golay pair at $n/10$. Section 6 proves the five-point tiling classification without a finite enumeration. The number of ordered pairs at $10k$ giving this descent is $32\sum_{h\mid k}A(h,k/h)$, where $A(h,l)$ counts ordered binary complementary array pairs of shape $h\times l$.
* For any odd $p>1$, at length $10p$ the first even value is impossible at both moduli $5$ and $p$. Primality of $p$ is unnecessary.

### What this implies at length 170

For a hypothetical pair, the corresponding disjoint column of norm 85 has no nontrivial integral two-square factorization. Corollary 1.3 gives the following constraints.

| Modulus | Least odd energy | Lower bound on positive even energy |
| ---: | ---: | ---: |
| 5 | 25 | 20 |
| 17 | 289 | 68 |
| 85 | 7225 | 170 |

The last even bound would be attained. The first two are lower bounds only. No argument forces a short solution at a proper odd divisor here. Neither existence at 170 nor the unrestricted length conjecture is settled.

## Independent checks

These are controls on the proofs. The general conclusions use no finite search. Run from this directory with Python 3.10 or later and a C++17 compiler, with assertions enabled.

```sh
set -e
out=$(mktemp -d)
python3 -B audit/returns.py
c++ -std=c++17 -Wall -Wextra -pedantic -O3 audit/check.cpp -o "$out/check"
"$out/check"
python3 -B audit/arrays40.py
c++ -std=c++17 -O3 ../division/first/bases.cpp -o "$out/bases"
"$out/bases" > "$out/pairs.txt"
python3 -B audit/symmetry.py "$out/pairs.txt"
```

* [First-return search](audit/returns.py) tries arbitrary integral coefficients, including negative exponents up to translation, and counts all first returns of cost at most ten at lengths ten and twenty. It checks the separate product and split descriptions and the five-site tilings through length 100. The exact cover test found 108 tilings in 16,318 parameter triples. The modulus-25 example at length 100 uses a separate binary relation search with 419,057 states.
* [Direct checks of determinants and seeds](audit/check.cpp) generate all ordered pairs at lengths ten and twenty from ordinary lag sums. The program checks every common five-site support of span less than $n$, which follows from the no-overlap factorization, and every signing up to common negation. Of 1,088 ordered pairs at twenty, exactly 512 pass. Each has a unique dilation and four seeds. Reversing only the second row changes the answer on every concatenation tested.
* [Array check](audit/arrays40.py) tests all 256 sign choices for each of the 32 seed classes and three spacings at forty. There are 1,024 distinct successful outputs per spacing. It also verifies the example of Proposition 8.2.
* [Successive symmetries](audit/symmetry.py) uses the independent [base search](../division/first/bases.cpp). At lengths 40 and 52 it generates binary products and their row symmetries, testing each distinct result by its original lag sums. It compares the stopping time with a direct seed congruence test. The inputs have the counts of [Borwein and Ferguson, Section 7](https://www.norbertwiener.umd.edu/crowds/documents/borwein_ferguson.pdf).

| Length | Modulus | Pairs tested | Stopped after one step | Two | Three |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 20 | 5 | 1088 | 576 | 512 | 0 |
| 40 | 5 | 9728 | 3328 | 3328 | 3072 |
| 52 | 13 | 512 | 256 | 256 | 0 |

## Lean 4

The complete short-solution criterion in Theorem 1.1 starts from the [original binary and complementary predicates](../lean/Golay.lean). [OddEnergy.lean](OddEnergy.lean) defines `Frame`, collecting only the two binary rows, their positive length, nonwrapping equations and the odd divisor conditions.

| Modules | Statements checked |
| --- | --- |
| [Parity](Parity.lean) and [OddEnergy](OddEnergy.lean) | Integral projections, energy divisibility and the odd lower bound |
| [Perturb](Perturb.lean) and [Binomial](Binomial.lean) | Ternary entries and exact constant norm at energy $2d$ |
| [Window](Window.lean), [Tallies](Tallies.lean) and [Coincide](Coincide.lean) | Odd window and prefix counts, paired sites and equality of supports |
| [Factor](Factor.lean) | `factor_iff` in both directions and `quotient` including norm and exact tiling |
| [Orbit](Orbit.lean) | All short solutions, attainment of the least odd value and the lower bound if there is no short solution |

Rebuild with Lean 4.19.0 and [mathlib at c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). Set `MATHLIB` to a built checkout.

```sh
set -e
out=$(mktemp -d)
cp ../lean/Golay.lean ../lean/Mirror.lean ../gaps/FoldEnergy.lean ../division/*.lean ./*.lean "$out"
cd "$MATHLIB"
deps=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$deps"
cd "$out"
for unit in Golay Mirror FoldEnergy ModularOdd LaurentDiv IntegralSupport Words Split \
            Parity OddEnergy Perturb Window Tallies Binomial Coincide Factor Orbit
do
  lean -j1 -s 65536 -DwarningAsError=true -o "$unit.olean" "$unit.lean"
done
```

The clean build passed with warnings as errors. The named results use only the standard foundations `propext`, `Classical.choice` and `Quot.sound`. The split equivalence, the symmetry test, the tiling classification, the counting and descent theorems and the finite controls are outside this Lean proof.

## Provenance

The [earlier product argument](../ternary-product.md) assumes a given factorization. The [previous five-site classification](../reflected-five.md) used interval and automaton calculations. The paper adds a criterion from the congruence alone and a direct proof about arbitrary spacings. See the [related division theorem](../division/) and the [source review](../status-2026-12-14.md).

Nazeeh Abdul-Hadi developed the research framework, selected and directed this investigation and specified its verification and publication requirements. OpenAI Codex developed the mathematics and Lean proofs, wrote the programs, verified the references and prepared the manuscript. Two fresh-context reviews examined the short-column argument and exact count separately. They supplied the independent first-return search, count tests and first-discrepancy argument. Both sets of checks were independently replayed.

The ZIP contains a single amsart file with its bibliography. Unpack it into an empty directory and run `pdflatex -no-shell-escape -halt-on-error short.tex` three times. The PDF was built that way and all 14 pages were inspected after rendering.
