# Review, replay and open question

The question in [research-plan entry 22](../../RESEARCH_PLAN.md#m22) concerns the infimum over laws at each horizon. The [ORdős entry](https://ordos-problems.github.io/problems/kunit-prophet-iid-monotonicity-in-T.html) and its [machine-readable record](https://ordos-problems.github.io/api/problems/kunit-prophet-iid-monotonicity-in-T.json) listed the general problem as open on 2 December 2026. The [Evidence Press claim](https://www.evidencepress.org/releases/iid-multiunit-prophet-limits/) is a fixed-capacity limit theorem. Its authors explicitly leave open whether that limit equals the infimum over horizons. The primary [finite-horizon characterization](https://arxiv.org/html/2205.00588v5) supplies the exact program and the single-choice recurrence. The catalogue attributes single-choice monotonicity to earlier work. The present single-choice proof uses the finite recurrence directly. The status check establishes no historical-priority claim.

## Independent checks

A separate Codex reviewer, working in a fresh context, derived a second sign proof for the single-choice mesh update. The reviewer checked the recurrence against Jiang–Ma–Zhang, including strictness, the input domain and the $n=1$ endpoint. For the first interior diagonal the reviewer checked the bounded additive Hill–Kertz recurrence against Allaart’s author manuscript (Section 2, following Remark 2.5), reconstructed the bounds on the two-rejection example, and ran both the large-capacity and finite-range certifiers. The reviewer also checked the thinning theorem and the compact adversary characterization. The reviewer independently reproduced both endpoints of the ten-decimal bracket from the backward recurrence, verified the integrated review packet, and reported a missing link to this review record, which has since been added. Allaart’s displayed recurrence was verified directly; access to the original 1982 full text was unavailable to the reviewer. Two wording changes to the compact formulation clarify the rounding identity and the absence of a finite horizon cutoff. This was an internal AI review. External mathematical review remains outstanding.

The reproducible review packet is `691492de4c08cfefa071fd1d5ddacf2a49122e0678d89353a3df52d883c6efa7`. Run `stack+ review verify ID --current` in this folder with that ID. The packet pins the manuscript, arguments and source programs named in its manifest.

## Reproduction

Use ordinary Python 3 with assertions enabled. Run the following from the problem folder.

~~~sh
python3 lower.py
python3 upper.py
python3 one-rejection/verify.py
python3 one-rejection/decision.py 3 0.9336531698
python3 one-rejection/decision.py 3 0.9336531699
python3 near-capacity/verify.py
python3 near-capacity/finite/verify.py
python3 coupling/replay.py
tectonic adjacent-horizons.tex
~~~

The short-horizon lower certificates cover the continuum of quantiles. The long-horizon upper certificates use optimal Bellman rewards on specific laws. The finite verifier uses outward rounding, checks the two capacity ranges separately and treats every integer in each range. The large-capacity argument is uniform beyond the cutoff.

With Lean 4.19.0, `lean Lower.lean` and `lean Upper.lean` check the earlier pilot arithmetic. Run `lean Thinning.lean` to check the pathwise count of deleted pairs and the capped-count shortfall inequality for arbitrary natural counts. The [scalar Lean project](scalar-lean/README.md) records its local calculus theorems, dependencies and replay instructions. The derivative formula and strict local derivative sign compiled with only the standard dependencies `propext`, `Classical.choice` and `Quot.sound`. The probability model, identification of the optimal ratios, averaging to a uniform mesh, and all-capacity comparison have written proofs. An end-to-end Lean proof of these results remains open.

## What remains

For $k\ge2$ and $T\ge k+2$ the positive error in the [one-sided estimate](thinning.md) leaves the adjacent sign undecided here. The [exact examples](coupling/README.md) defeat simple transformations of every law, even after optimizing the retention probability. A multi-unit extension of scalar balancing must respect the joint flow of all remaining-capacity states. The [compact formulation](compact.md) gives a way to test a proposed finite violation against every competing law at the longer horizon. The [one-rejection recurrence](one-rejection/recurrence.md) resolves one face of this problem but ceases to be scalar when two or more rejections remain. Further pairwise numerics alone would leave the unrestricted comparison open.
