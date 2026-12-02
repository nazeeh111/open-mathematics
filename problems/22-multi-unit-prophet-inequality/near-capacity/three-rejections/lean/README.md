# Kernel replay of the three-selection hard-law arithmetic

[HardLaw.lean](HardLaw.lean) evaluates the hard law from [the top-three upper certificate](../upper-instance/README.md). It uses 512 coarse Bellman steps, an alternative to the finer Python replay. The shorter coarse computation is sufficient for an additive gap above \(0.22\) for all horizons \(N\ge10{,}000\), using the same common-refinement estimates. This bound suffices for the large-capacity second interior comparison.

The kernel verifies the following quantities at scale \(10^{12}\).

- The rounded-up three-slot online endpoint is \(2047286536027\). The proof checks eight 64-step checkpoints, then links the checkpoints to the ordinary 512-step recurrence by induction.
- The rounded-down Poisson prophet bound is at least \(2268802536693\). The bound uses the degree-40 positive Taylor sum for \(e^\lambda\) on each reward layer and rounds each capped-count deficit upward.
- The common-refinement allowance \(3W/10000\) is \(1203222900\). The final checked inequality subtracts it and the online endpoint from the prophet bound and leaves more than \(0.22\).

The surrounding real-valued proof that these quantities bound expected rewards appears in the [upper certificate](../upper-instance/README.md). The Lean file checks the integer recurrence, Taylor arithmetic and comparison. It uses no Mathlib dependency, \(\texttt{sorry}\), \(\texttt{native\_decide}\), or problem-specific axioms. Its axiom commands report the theorem dependencies.

Replay with Lean 4.19.0.

    lean -s 65536 HardLaw.lean
