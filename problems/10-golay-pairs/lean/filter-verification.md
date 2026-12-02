# Finite-field filter descent in Lean

The two descent theorems start with the original integer rows of a binary aperiodic Golay pair and an ordinary modular coefficient equation. In the equation $AW^*-\lambda BW=0$, coefficients outside the row interval are zero, including all trailing coefficients of the product. For each listed filter $W$ and root $\lambda$, the conclusions apply to any positive row length.

| Theorem | Checked cases | Consequence |
| --- | --- | --- |
| [FilterLanguage.quartic_modular_descent](FilterDescent.lean) | Eight quartic filters at each of the roots 2 and 3 modulo 5 | The length is $10m$ and a binary aperiodic Golay pair exists at $m$. |
| [OcticLanguage.octic_modular_descent](OcticDescent.lean) | Four degree-eight filters at each of the roots 5 and 8 modulo 13 | The length is $26m$ and a binary aperiodic Golay pair exists at $m$. |

The kernel checks a deterministic certificate for every case. The initial history has zero padding on the left. Each valid transition appends a pair of signs and advances its partial block. At the right end, padding tests the remaining polynomial coefficients. Induction over the length of the word proves that an accepted word is a concatenation of the four specified signed blocks. For each degree-eight case the certificate uses 311 reachable states; including a rejecting sink gives the 312 states reported by the exhaustive Python automaton comparison.

[QuarticBlock.lean](QuarticBlock.lean) proves the exact block-substitution formula for the ordinary autocorrelations at every lag. The spectrum of lags can be described without complex arithmetic: for a block of width $w$ with Gram matrix $C I$, nonmultiples of $w$ have zero combined correlation, and lag $wk$ has $C$ times the outer rows' combined correlation at lag $k$. The finite Gram checks use $C=w$. The resulting equivalence in complementarity also holds for arbitrary integer outer rows.

The Python programs supply the finite-field candidate classification. The Lean proofs assume membership in the stated filter lists, independently verify the state certificates and Gram identities, and establish the necessary filter-to-block implication and length descent. Python additionally checks equality of the two finite-word languages in both directions. Deriving the original spectral filter from a prime divisor and the unrestricted length conjecture are outside this formalization.

## Replay

Use Python 3 and the Lean 4.19.0 toolchain pinned in this directory. From this directory run

```sh
python3 generate_filter_language.py
python3 generate_octic_language.py
git diff --exit-code -- FilterLanguage.lean OcticLanguage.lean
lean -j1 -DwarningAsError=true -o Golay.olean Golay.lean
export LEAN_PATH=.
for module in QuarticBlock FilterLanguage FilterDescent BlockFilterCore BlockFilterNorm OcticLanguage OcticDescent; do
  lean -j1 -DwarningAsError=true -o "$module.olean" "$module.lean" || exit 1
done
```

The generated modules contain the actual transition data and can be checked directly. Regeneration also checks that the Python constructions reproduce those data. The reported axiom dependencies are standard Lean foundations. No problem-specific axiom, placeholder or native-decision shortcut is used.
