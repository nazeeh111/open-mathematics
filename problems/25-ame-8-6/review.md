# Verification record · 2 December 2026

The target in entry 25 is unrestricted complex AME(8,6). A solution must meet all 35 square flattening tests. Complementary orientations give the other 35 marginal identities. All results in this folder are partial.

A separate GPT-6.1 Sol reviewer started without the construction chat history. It reconstructed the support proof using Stack+ review packets, checked the event partition and the forbidden orthogonal mate, and accepted the 1,656 bound. It checked both candidate rank histograms and mean purities, the controlled-phase argument, the repair bounds, and both conditional stabilizer restrictions. The scope of the published 56-oriented-cut product optimum is recorded in the candidate note.

The reviewer independently derived the three-copy block dimensions and contraction rules and replayed ordinary positivity, partial transpose and the 44,442 kernel rows. Its suggested regression checks for the expected rejection patterns were added to the scripts. It also derived the split two-copy transforms and verified both the dual upper bound and the primal relaxation value of 3/16. This review used AI and is separate from external peer review. The four-copy cyclic calculation has an additional direct Fourier-sum check in its construction run.

The seven-to-six reduction received a separate review of the probability bounds, compressed singular values, frame dependencies and determinant invariant. Replay confirmed the modular ranks and the component check over all 70 alignment patterns.

The Bell-code review independently recovered the tangent loss counts, curvature signs and conditional Pauli-orbit obstruction. A separate read-through confirmed the Eisenstein-integer norm replay, the per-cut scaling and the integer overflow bounds for the rounded tensor. The two endpoint conventions in the phase derivations differ by interchanging all four pairs. The construction note records the conversion.

An independent reviewer checked the rank-five symmetry bound by reducing projective commutators to an isotropic additive code and counting its two lowest nontrivial dual weights. It also checked the involution criterion, the parity bound, both exterior-square projection cases and the signed-graph kernel argument. It also checked the Smith invariant count and the 40-feature bound, the entropy extension to arbitrary real magnitude factors, and the complement-graph proof for independent cube-root edge gates. The positive control is reproduced by the wedge search script.

The rank-five follow-up received separate reviews of the odd-spectrum argument, the 817 graph records, the deficiency-count reduction, and the six candidate center cases. Direct byte inspection confirmed the purity table uses tab separators. An independent run checked the rounded tensor norm and all 35 exact cut purities. The [near-tensor certificate](five_near.md), [rank test](five_ranks.md), and [catalogue audit](five-catalogue.md) give their replay commands and input provenance.

For reproduction, run these commands from the problem directory with Python 3 (ordinary mode, with assertions enabled).

```sh
python3 candidate.py
python3 seven_projection.py
python3 rs_kernel_probe.py
python3 bell_constraints.py
python3 bell_tangent.py
python3 bell_curvature.py
python3 bell_moment.py
python3 five_check_code.py
python3 five_channels.py
python3 five_glue.py
python3 five_lp.py
python3 five_fourier.py
python3 rank_filter.py
python3 ternary_edges.py
python3 parity_probability.py
python3 wedge_search.py
python3 support.py
python3 sector_purity.py
python3 split_purity.py
python3 enumerator.py
python3 enumerator_three.py
python3 enumerator_kernel.py
python3 ppt_three.py
python3 four_cycle.py
```

The finite checks and the [Lean development](lean/README.md) certify the stated computations at their documented scopes. The remaining gap is the simultaneous realization of all cut equations by a single complex amplitude tensor, or a proof of its impossibility. A candidate extending the present construction must repair all seven failing complementary pairs. A nonexistence argument using permutation moments needs constraints beyond the feasible systems exhibited here.

## Seven-site extension checks

The [extension argument](seed-extension.md) was independently reviewed for the Steane projector and the scope of the error-span criterion. The [two-dimensional example](seed_closure.md) has separate amplitude and error-span verifiers. The Lean syndrome module verifies the finite inequalities. An exploratory search over four-branch rectangular graph translations tested 72 rectangles from 100 sampled rank-five binary codes, finding no compatible translate. Replay from this directory with the following commands.

```sh
c++ -O3 -std=c++17 fourbranch.cpp -o /tmp/ame25-fourbranch
/tmp/ame25-fourbranch 100
```

## Six-site separability graph, 3 December 2026

An independent Codex reviewer checked the disjoint-pair rank argument, the product-basis and spin-flip proof excluding a three-edge path, the tensor-factor argument excluding three disjoint pairs, and the use of partial transpose in the star certificate. The path also has a separate 51-row exact inequality certificate. Run the following from the problem directory.

```sh
python3 -B six_count.py
python3 -B six_count_direct.py
python3 -B single_separable.py
```

The first program replays the compressed integer certificates for four- and five-edge stars, a path and two incident edges plus a disjoint edge. The second implementation expands all labelled elementary subsystem masks for both stars. On the four-edge star both obtain the same upper bound of −486378899150884771/108 for a positive weighted sum of nonnegative sectors. The third checks feasibility for one distinguished six-set from exact rational moments. The direct dense Gram-matrix check on the previous 27-word code also passed for the four physical cuts tested by `six_word_cuts_search.py --dense --steps 0`. The formal problem statement and the supplied graph-state paper were rechecked on 3 December. Unrestricted existence remains open.
