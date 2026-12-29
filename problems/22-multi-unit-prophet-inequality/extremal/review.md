# Verification and remaining sign

The ORdős catalogue again listed Problem 58 as open, with zero submissions, on 2 December 2026. These results describe an optimizer and a sufficient route to the adjacent inequality. The independent [fixed-capacity limit claim](https://www.evidencepress.org/releases/iid-multiunit-prophet-limits/) leaves this finite comparison open.

A separate Codex reviewer checked the conditional spread establishing nonattainment, the compact support and positive escaped mean, the visiting and selection measures including their atoms at zero, and the support of an optimal word flow. The reviewer identified ambiguous wording about which live states can persist in a cut above the largest atom. The corrected argument applies to states still inside that cut. The reviewer also checked the local beta-bin certificate, the criterion for strict decrease using a short optimizer, and the disjointness of compact optimizers across horizons. These are internal AI reviews. Historical priority and external peer review have not been established.

The reviewer also replayed the one-choice transfer verifier and checked the analytic range, its use of the earlier independent mesh theorem, and the general local convexity-error telescope. A further review of the [binary-overlap formulation](overlap.md) confirmed its beta benchmark comparison and the failure of full overlap domination even for an optimal three-draw flow.

The [one-choice proof](single-unit-transfer/README.md) verifies the same-optimizer approach at every horizon above one. Its exact finite check uses floating point only to nominate brackets, which are validated by integer powers and rational arithmetic. At larger horizons its analytic parameter bound uses the earlier, independently established [one-choice mesh theorem](../single-unit.md). For multiple choices, the [local convexity-error sum](increment.md) gives a criterion for transfer of the specific compact optimizer. A [later proof](../nearby-law/review.md) verifies the criterion for every sufficiently large two-choice horizon. An [exact example](compaction/README.md) shows that thinning and then maximizing the longer prophet benchmark subject to its Bellman data does not give the comparison for all compact short laws.

Run from the extremal folder:

~~~sh
python3 single-unit-transfer/verify.py
python3 compaction/verify.py
~~~

The [Lean project](lean/README.md) checks the binomial polynomial identity used by the stationarity proof at arbitrary integer capacity and positive horizon. Lean 4.19.0 reported only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. Nonattainment, the Bellman interpretation, the beta-distribution identities, the variational conditions and the one-choice transfer retain written proofs.

The reproducible review chain is stored in the containing Problem 22 folder. The packet for the one-choice transfer and general error bound is `10b1065bc34348bb3d748b5599e3fce0ad896b9d7c45b9b60fe0bd250c9808e8`. The final child packet for the overlap formulation is `cee0baa2bd7c67cba406cd033fbc457def387c3f404071795d732889cbc36bf4`. The historical checks refer to the note versions pinned in those packets. The current guide links to subsequent work on the fixed-law comparison. The packet history pins the underlying stationarity, beta and compaction arguments reviewed in the preceding stages.
