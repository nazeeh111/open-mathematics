# Lean checks for geographic information retrieval

Run the checks from this directory with Lean 4.19.0.

```sh
lean Parameters.lean
lean FarDecoding.lean
lean Cycle.lean
lean History.lean
lean GeographicCut.lean
```

All files use only Lean's standard library. Their axiom audits report subsets of `propext`, `Classical.choice`, and `Quot.sound`. The files include executable proof examples for the floor boundary, both cases of the two-cost estimate, and decoding on a two-position database.

## Parameter costs

In [Mazor and Pass, Theorem 8 and §5.1](https://eccc.weizmann.ac.il/report/2026/347/download/), the GIR construction uses the RIR tolerance `δ/4`, address width `u = 2k`, and `(g^u)^2` copies per complete block. For rational `δ = a/b` with `b > 0`, `trim_pos_iff` shows that `floor(δ k/4)` is positive precisely when `8b ≤ a u`. For `δ = 1/b` and `g ≥ 2`, `reciprocal_trim_block_lower_bound` gives at least `2^(16b)` copies per complete block.

`enumeration_or_block_lower_bound` treats `N` variables, a positive bucket count `t ≤ u`, and alphabet size `g ≥ 2`. The two modeled costs are the number of binary assignments of `floor(N/t)` variables and the number of copies in a complete address-pair block. If `s² ≤ N`, at least one cost is at least `2^s`. If `t ≤ s`, the floor still permits `s` binary variables. If `t > s`, the address width already exceeds `s`.

`no_uniform_polynomial_bound` gives, for every coefficient, degree, and minimum size, a size at or above the minimum where the larger modeled cost exceeds that polynomial bound for every admissible parameter choice. The reciprocal specialization gives the same conclusion with `δ = 1/g`, `t = g`, and positive trim. The runtime interpretation requires an implementation that enumerates all assignments in a bucket of at least `floor(N/t)` variables and materializes a complete block. The theorem concerns the costs of those two explicit steps. It leaves open the cost of implicit or replacement constructions and of different parameter regimes.

## Far-only decoding

`hint_injective_on_anticode` takes an arbitrary read relation `Far` and a set of database positions containing no permitted read pair. For each target inside the set, all readable entries lie outside it. On databases fixed to the same symbol outside the set, the read interface therefore provides identical values. Exact decoding from that interface and equal hints forces equality at every position in the set and hence equality of the databases. This kernel statement supplies the injectivity step. Counting the domain and the hint alphabet for a concrete anticode is a separate step.

## Complexity definitions

The polynomial-bound theorems quantify over natural numbers and the abstract decoding theorem quantifies over functions. A machine-level P versus NP statement can use Mathlib's `Turing.TM2ComputableInPolyTime`, which bundles an encoded deterministic machine, a polynomial over the naturals, and a proof of correct output within that polynomial evaluated at the encoded input length. [Mathlib v4.19.0, TMComputable.lean](https://github.com/leanprover-community/mathlib4/blob/v4.19.0/Mathlib/Computability/TMComputable.lean#L181-L192).

The separate Formal Conjectures project defines decision problems as `List Bool → Bool`. Its `ComplexityTheory.P` is the set of polynomial-time such functions under the canonical bitstring encodings. Its `ComplexityTheory.NP` is the set of functions with a polynomial-time Boolean verifier on pairs of bitstrings and an existential certificate bounded in length by a polynomial in the input length, with acceptance equivalent to having an accepting certificate. Those classes identify the interface for a machine-level complexity claim and are outside the imports of these checks. [FormalConjecturesForMathlib.Computability.Complexity](https://google-deepmind.github.io/formal-conjectures/src/FormalConjecturesForMathlib/Computability/Complexity/).


At the inspected upstream revision the open declaration `ComplexityTheory.P_ne_NP` uses an admission. The local files do not import it. Proving `P = NP ∨ P ≠ NP` by excluded middle would also leave the requested choice unresolved. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/d0fda0934a9d758a213534fe0c14936c4386f777/FormalConjectures/Millennium/PvsNP.lean)

## Signed cycles

[Cycle.lean](Cycle.lean) represents a cycle by an ordered list of error/sign pairs and a walk with an explicit starting bit and a repeated closing endpoint. It proves that closure and the edge equations admit precisely the two walks from the two possible starts when the parities agree, and none when they disagree. The characterization uses only `propext`; witness distinctness is axiom-free. The generating-function identities and the complexity equivalence in the [decision audit](../decision-statistics.md) are separate mathematical proofs.

## Identity-transition check

[History.lean](History.lean) uses a Boolean function on `Fin m` as input. It puts the value at index i in row 2i+1 and sets all even and outside rows to false. Through row 2m every adjacent pair agrees exactly when all function values are false. Each true index gives an explicit mismatched edge. Lean uses `propext` and `Quot.sound` in this audit. Compiling a 3-CNF to an evaluator of that function, measuring its bit cost and relating the result to complexity classes are justified separately in the [history audit](../succinct-histories.md).

## Independent bits across a cut

[GeographicCut.lean](GeographicCut.lean) checks that exact decoding of each of s independent Boolean target bits with fixed reader-side data yields at least 2^s distinct attained hints. The proof produces an injection into the hint type and derives cardinality and fixed-bit-budget bounds. The argument selecting the cut and the extension to variable-length encodings are in the [geometric proof](../direct-retrieval.md).

The theorem `pinned_sat_iff` in the same file proves that the pinned graph clauses admit an assignment exactly when each edge has a free endpoint. Its reverse implication constructs that assignment by complementing the pin bits.
