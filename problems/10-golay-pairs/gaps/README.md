# Short gaps in the agreement set of a binary Golay pair

[Paper](gaps.pdf) · [LaTeX](gaps.tex) · [Self-contained arXiv source](gaps-arxiv.zip)

Normalize the rows to agree at position zero. At length $2m$ there are exactly $m$ agreement sites. Count the missing sites between the first and last agreement, whether consecutive or separated. Denote this count by $y$. The orientation is fixed throughout each count.

**No binary aperiodic Golay pair has exactly five missing sites.** This is the first impossible positive value. Here are all lengths and counts for the first five positive values, over all half-lengths of either parity. Interchanges and simultaneous changes of sign are counted separately.

| $y$ | Lengths | Distinct (length, agreement set) choices | Ordered pairs |
| ---: | --- | ---: | ---: |
| 1 | 4, 10, 26 | 3 | 40 |
| 2 | 8, 10, 20, 52 | 4 | 112 |
| 3 | 8, 10 | 2 | 48 |
| 4 | 10, 16, 20, 40, 104 | 6 | 512 |
| 5 | None | 0 | 0 |

Theorem 1.1 gives the individual counts. Each record in [small.jsonl](small.jsonl) gives the gap, coverage counts, a list of families and the survivors. Each survivor specifies the length, the high half of the agreement mask as an integer with bit zero at $m$, the number of ordered pairs and one pair in increasing site order. The lower half is forced by reflection.

When the agreement sites occupy two intervals and $m$ is odd, the gap is a single run and $m=4ky+1$ with $y$ odd. For $y>1$ the paper proves

$$
k<32y^2+80y+160.
$$

No such pair has $1<y\le25$. The bound holds for arbitrary odd gaps and uses no search over gap values. It complements the [bound on the gap for fixed $k$](../two-interval-operator.md). The unrestricted length conjecture still permits candidates starting at 170.

## Reproduction

Start in this directory. Use Python 3.10 or newer with assertions enabled. The two searches use only the standard library. They stop on a failed check or an inconclusive integer test. The clean auxiliary replay uses a C++17 compiler and a little-endian host.

```sh
set -e
out=$(mktemp -d)
python3 -B outer.py > "$out/outer.jsonl"
cmp "$out/outer.jsonl" outer.jsonl
python3 -B small.py > "$out/small.jsonl"
cmp "$out/small.jsonl" small.jsonl
python3 -B audit/verify.py
```

* [small.py](small.py) covers all arrangements, using the partition equations over the binary polynomial ring. It tests every reconstructed solution against ordinary, nonwrapping products on the original rows. The count at gap one uses the analytic bound in Section 6.
* [outer.py](outer.py) implements the layered elimination and the two-interval calculation. It records the first occurrences, periods in $k$, counts passing sign parity and last offsets used, as in [outer.jsonl](outer.jsonl). Its final tests solve simultaneous integer character sums. A repeated tuple handles a whole infinite progression of lengths.
* [The separate replay (by the author)](audit/verify.py) first groups all binary rows through length 16 by their original correlation vectors. It computes the possible colors from direct incidence equations and changes the pivot order. It keeps five outer layers and branches on signs of physical sites. The separate and primary calculations (both by the author) give the same 712 ordered pairs at gaps one through five and the same exclusions. The independent computation reduces the carried equations to canonical row spaces. At gap five these repeat earlier in some families, giving 164 representatives passing sign parity. Replaying those spaces over the exact primary ranges recovers all 178 entries in Table 3. There were 536 direct comparisons at eight block counts in each of the 67 systems. All agreed, including the 66 cases reaching the integer tests. The C++ search aborts on a survivor or an unproved period.
* A separate analytic review checked the two ends, the scalar equations, the Laurent identities and the period bound. The commands below reproduce its controls. For $y=3$ at the cutoff $k=688$, all 589 predicted long-period rows follow from the physical lag differences. Changing the period by one invalidates all 589 tests. The certificate check reads the 12 pairs of rows from the paper and perturbs the transition and closure data.

```sh
set -e
for check in transition certificate support controls direct_lags scalar
do
  python3 -B "$check.py"
done
```

## Lean 4

Use Lean 4.19.0 with [mathlib at c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). Set `MATHLIB` to a built checkout. The following uses a fresh output directory.

```sh
set -e
out=$(mktemp -d)
cp ../lean/Golay.lean ./*.lean "$out"
cd "$MATHLIB"
deps=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$deps"
cd "$out"
for unit in Golay LaurentBits Transition FoldEnergy FoldProgression GapBound SmallGaps
do
  lean -j1 -s 65536 -DwarningAsError=true -o "$unit.olean" "$unit.lean"
done
```

* [SmallGaps.lean](SmallGaps.lean) proves existence for all 15 entries of Theorem 1.1 from the original [binary predicates](../lean/Golay.lean). It checks the entire agreement set and every positive lag.
* [LaurentBits.lean](LaurentBits.lean) and [Transition.lean](Transition.lean) check 384 transition entries and 16 closing entries on the unit columns over the binary Laurent ring, with two independent variables.
* [FoldEnergy.lean](FoldEnergy.lean), [FoldProgression.lean](FoldProgression.lean) and [GapBound.lean](GapBound.lean) prove the numerical bound from the two signed rows' integer lag equations, mass and periodic signs on the specified interior progression.

The formal proofs have no holes or added axioms. Their reports use at most the standard foundations `propext`, `Classical.choice` and `Quot.sound`. The derivation of the periodic signs, the passage to the finite systems, the search coverage and the exact counts use the mathematical proofs and independent computations outside Lean.

## Sources and contributions

The [gap-one theorem](https://doi.org/10.1016/0196-8858(91)90014-A) of Eliahou, Kervaire and Saffari is discussed by [Jedwab and Parker, Section 5](https://www.sfu.ca/~jed/Papers/Jedwab%20Parker.%20Golay%20Barker.%202009.pdf#page=11). The paper includes a proof for this normalization, including length four. See also [Borwein and Ferguson](https://www.norbertwiener.umd.edu/crowds/documents/borwein_ferguson.pdf) and the prior repository results for [one change](../swaps/), [two intervals](../two-intervals.md) and [gap three in two intervals](../two-interval-three.md). The literature and repository search located no prior proof of the full tables or the polynomial length bound. This is a search report and carries no claim of priority.

Nazeeh Abdul-Hadi developed the research framework, selected and directed the problem and set the verification and publication requirements. OpenAI Codex developed the arguments, implemented and ran the searches and Lean proofs, checked the literature and wrote the paper. Two fresh-context reviews examined the uniform proof and the finite classifications separately.

The arXiv ZIP has one amsart source with its bibliography included. Extract into an empty directory and run `pdflatex -no-shell-escape -halt-on-error gaps.tex` three times. The PDF was built from that extracted source. All 18 rendered pages were inspected.
