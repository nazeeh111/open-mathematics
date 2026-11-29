# A window-first attempt at a counterexample

Instead of choosing a word for its autocorrelation and testing its windows, we started from an m-sequence and permuted its window labels. This produced two explicit nonlinear candidates. Both fail ideal autocorrelation.

| Order | Positions changed | Distinct nonzero windows | First nonideal lag | Signed correlation there |
|---:|---:|---:|---:|---:|
| 11 | 32 | 2,047 | 12 | $+3$ |
| 15 | 96 | 32,767 | 15 | $-193$ |

The [order-eleven construction](flat/) swaps pairs of labels on affine subspaces. If a switch in this construction were ideal, its additive period space would be stable under squaring and would have to contain the whole field at order eleven. This rules out the construction at all power-of-two orders at least four and at odd prime orders at least five where 2 is primitive modulo the order.

The [order-fifteen generator](flat/escape15.md) deliberately escapes that proof. Its forced period space has dimension five, leaving 1,024 cosets to work with. The single nonempty switch surviving the disjointness test gives the second word in the table. Allowing [overlapping commuting swaps](overlap/) yielded the same two possibilities, including the empty switch, below the stated size cap. A separate [direct test](flat/simultaneous.py) also allowed noncommuting corrections using up to one full-length orbit and any short orbits. Neither word is evidence against the conjecture; each fails a specific required lag.

A broader [scalar-filter theorem](conjugacy/#two-constant-directions-of-the-scalar-filter) rules out nonlinear filters with two independent constant additive derivatives at the indicated prime orders, without a restriction on how many bits change. [Lean 4.19.0](conjugacy/lean/) verifies the separate implication from one constant derivative of the **full window map** to a linear scalar filter, expressed using an additive surjective shift and a direction whose orbit covers the chosen basis.

The [divisibility argument](divisibility/) returns to the parity gap. In order $n=2h$, a normalized ideal word has zero ones on the multiplicative subgroup of size $2^h-1$ and exactly $2^{h-1}$ on each other coset. At orders $n\ge4$, its shortest spectral relations of length three give even degree at every exponent involved. Three actual ideal words have this even-degree property and still have odd triple intersections. The unresolved question remains whether all the consecutive window constraints, together with ideality, exclude every such odd intersection.

Nazeeh Abdul-Hadi directed this final search for a structurally different construction. Codex designed and checked the candidates, proofs, programs, and Lean lemmas. This is a partial result with no claim of publication priority.
