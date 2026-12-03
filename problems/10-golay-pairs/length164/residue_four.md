# Missing-residue selectors at length 164

The complete finite scan checks **8,388,600 distinct nonregular selectors**. Exactly six admit parity partners, yielding eight ordered pairs. All eight have independent integer edge-parity contradictions. The two distinct regular selectors descend to the excluded length 82.

The scope is a normalized mirror agreement selector S with S(0)=1, missing one residue modulo four and satisfying a+b≥3 for the nonlinear valuations at f=0x17ce7d and g=0x1b4e5b. Partners are unrestricted. The prior high-valuation exclusion supplies this necessary bound: if one selector had total at most two, its partner would have total at least six. No claim is made that every Golay pair must have a missing residue.

## Affine spaces and multiplicity

Impose f^i g^(3−i) dividing S. Mirror pairs touching the empty class are fixed, with the reflected class full. The other pairs are free. Exact affine dimensions are:

| Empty residue | g³ | fg² | f²g | f³ |
|---:|---:|---:|---:|---:|
| 0 | inconsistent | inconsistent | inconsistent | inconsistent |
| 1 | 20 | 10 | 10 | 20 |
| 2 | 20 | 10 | 10 | 20 |
| 3 | 21 | 11 | 11 | 21 |

The generator uses mirror variables and low pivots. The verifier independently writes S=UQ, uses quotient coefficients as variables and eliminates with high pivots. It checks every supplied affine basis, including its dimension, independence and constraints.

Multiplicity two or three at any nontrivial root of J41 is impossible. Multiply S by a monomial to put the empty class at three. The full reflected class becomes zero or two. Write

    P=P0(z⁴)+zP1(z⁴)+z²P2(z⁴).

The full component is a monomial multiple of J41(z⁴), which vanishes at such a root α. Hasse derivatives give D1P=P1(z⁴), D2P=P2(z⁴), D3P=0. Multiplicity at least two implies P1(α⁴)=0. If the full component is P2, then P2(α⁴)=0 directly. If it is P0, the equation P(α)=0 gives the same conclusion. Thus multiplicity is at least three, and D3P=0 raises it to at least four. Monomial multiplication does not change multiplicity at nonzero roots.

Consequently g³ implies g⁴ and f³ implies f⁴; the mixed spaces are contained in the extreme spaces. This collapse is also checked on every affine base and direction. Only the six extreme spaces need enumeration. They contain 8,388,608 raw assignments. Their only overlaps are the two regular period-four masks, encountered eight times altogether. All 8,388,600 nonregular assignments are distinct.

## Complete partner and sign checks

The first four extreme spaces have no nonregular parity-feasible selector. Each empty-three extreme space has three feasible first selectors and four ordered partners. For every survivor, the verifier independently solves all 327 ordinary coefficient equations ST=J(S∩T) directly in the 164 coefficients of T, together with mirror and normalization. The entire partner set matches the lag scanner exactly.

Every pair has an explicit contradictory subset of sign-lag equations, verified by direct edge-incidence enumeration. A compiled length-10 positive control recovers the known pair (0x2f, 0x57). Nonregular examples at lengths 36 and 60 pass parity; they are retained as warnings against an unsupported universal missing-residue theorem.

## Reproduction

The single clean-checkout command compiles fresh binaries, checks controls and replays both complete computations:

```sh
python3 length164/high_repeating_publish.py
```

Use `--recompute` to rerun the exhaustive enumerations. Generated files stay under `length164/.run/publication`; receipts permit timing variation and do not require a particular executable hash. Receipt-only replay is `python3 length164/residue_four_review.py`. It reads the deterministic bundled gzip log and committed affine-space receipt, checks all mathematical counts, regenerates the eight exact sign certificates and writes its report under `.run`.
