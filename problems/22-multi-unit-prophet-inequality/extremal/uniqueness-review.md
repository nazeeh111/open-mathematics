# Review of the limiting adversary

On 2 December 2026 the [ORdős record](https://github.com/ordos-problems/ordos-problems.github.io/blob/main/api/problems/kunit-prophet-iid-monotonicity-in-T.json) still listed the general adjacent comparison as open with zero submissions. The [uniqueness proof](uniqueness.md) determines the short minimizing limit. The remaining mathematical question is the sign after advancing the horizon or reoptimizing there.

A fresh Codex reviewer checked contact-bin coverage, contraction for unordered input heights, the weak-limit call and order-statistic estimates, and the strict separation of the minimizing sequences for two distinct nontrivial horizons at the same capacity. The reviewer independently replayed all 63 [one-rejection transfers](../one-rejection/transfer/README.md) through short horizon 64 and checked the scaling and rounding of the decision and body recursions. This is an internal AI review.

The transfer and final uniqueness packets are `5590680186aba35dc368a0544e19d31caac4f7b915450023195d83671ba647bb` and `6b83cf27b250e7c9200ceff93866e154cee11a296d21eda6445174ba0a799419`. From the Problem 22 folder run `stack+ review verify ID --current` for the relevant packet. The extended replay through short horizon 100 is recorded in packet `eb030a00885a616e4e8e8692a2e03b933d41bc6fe40eab37d2a484705b310985`.

Lean 4.19.0 checked the finite coupled expectation, clamp update, equivalence to Bellman marginals, geometric contraction and uniqueness of fixed heights. The contact-set argument and weak convergence of minimizing sequences are in the written proof. [Formalization and replay](uniqueness-lean/README.md)
