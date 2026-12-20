# Verification of the long-horizon comparison

## Statement and prior work

The [paper](time.pdf) treats the [ORdős question](https://github.com/ordos-problems/ordos-problems.github.io/blob/main/api/problems/kunit-prophet-iid-monotonicity-in-T.json) for every longer horizon $N\ge130000$. The shorter law is arbitrary and the longer infimum is fixed before the comparison. The original known-law model is unchanged. The theorem applies to deterministic decisions and decisions using an independent random seed.

The [threshold dual](../threshold-duality/) supplies the pooled law of the labels, and the [deletion construction](../monotonicity/) supplies the common state and its two successors. The [stopped-moment estimate](../stopped-moment/) gives a lower bound on the loss. The earlier [two-selection proof](../two-choice-kernel/) uses two types of hinge. Changing the linear hinge at the forced suffix proves Lemma 6.1. The comparisons for large capacity use the [affine grids](../affine-bounds/), [deletion polynomials](../deletion-polynomials/) and [fourth-moment bound](../gaussian-comparison/).

The result concerns the difference at consecutive horizons. [Fang](https://hexagonmath.org/pdf/2612.00548v1#page=2) distinguishes that statement from the infimum over horizons for two selections. [Li](https://arxiv.org/pdf/2612.28096v1#page=50) studies convergence with one selection. The results in this directory extend the formal coverage of the general comparison and improve the uniform constant on the indicated domain.

## Independent readings

Four fresh Codex readers worked independently from fixed inputs. They reviewed the deletion and derivative argument, the spline estimates, the two arithmetic verifiers and the cases outside the strip. These are bounded internal AI reviews. No material error in the mathematical argument was reported. No external review is claimed.

* The first reader recovered the sign of the derivative correction even when one discrete step crosses several time knots. I rechecked the cancellation of the two linear terms at the incoming state and the limit comparison.
* The second reader noted that the spatial cutoff uses $k\ge4$. Section 4 now recalls the hypothesis $k\ge5$. The independent endpoint choices are necessary. In Remark 4.3 either common choice underestimates the midpoint by $1/864$. The [test](anc/opposite.py) checks the example and gives a second failure on the actual first band, at interval 2 and cell 80 with numbering from zero.
* The third reader reconstructed the coefficients by truncated squares for the first, minimum and final bands. The reader flagged that matching the packed inputs alone would leave the panel inequalities unchecked. Both full calculations appear separately below.
* The fourth reader checked the endpoint arithmetic and counted the remaining pairs by fixing $k$. [The supplied calculation](anc/ends.py) fixes the rejection budget and obtains the same count and largest capacity, $22495$.

## Arithmetic

The [primary calculation](anc/check.py) verifies all 30 bands and 1,090 intervals by directed arithmetic. Its [smallest rounded margin](verified/check.txt) is $0.002258569792$ on $2891\le k\le3440$. The [second calculation](anc/independent.py) reconstructs the shifts by integrating the changes in slope. It ignores the proposed price records, uses a separate logarithm bound and maximizes the power expression directly. Of [2,220,848 coefficient tests](verified/independent.txt) including repeated endpoints, 1,662,428 have positive arguments. The second minimum is greater than $0.0022603$.

The [encoder](anc/encode.py) matches the two affine grids and all thirty packed modules byte for byte. This is a data correspondence check. The proof terms of the individual interval tests are checked by the kernel.

## Lean scope

The [final module](../monotonicity/lean/Prophet58/ChannelComplete.lean) proves the long-horizon result including the passage to the original infima, the limit estimate and the finite equivalence. The [application](anc/Check.lean) writes each infimum as a greatest lower bound of the ratios on the original product spaces. Its [329 reports](verified/lean.txt) include both applications, 13 previously checked dependencies and 314 new declarations. Propositional extensionality, classical choice and quotient soundness are the only allowed axioms. The [input tests](verified/pin.txt) reject omissions and substitutions. The [source tests](verified/sources.txt) reject a missing module and a changed byte.

A further internal review checked the formal statements against both versions of the original probability problem, including the passage to separate infima and the finite restriction. It matched the 564 archive members, the 521 imported Lean sources and all 329 dependency reports. A separate decoder matched 335,638 packed digits from the 30 bands and checked 613 prices. The largest digit needed 44 of the 54 available bits. The application ran against project objects built with the pinned dependencies after byte comparisons of the complete import closure. The clean document builds below concern the manuscript.

The earlier [all-horizon mathematical comparison](../monotonicity/) also covers the finite remainder. Its numerical cost estimates for that remainder have no role in the formal equivalence. An equivalence with a finite problem does not prove that problem in Lean.

## Publication files

The 564-file source archive includes the preprint, the arithmetic inputs, the verification programs and a versioned Lean project. In two independent extractions three passes of pdfLaTeX with shell escape disabled gave byte-identical 16-page PDFs. Every rendered page was inspected, with identical pages compared against previously inspected renderings. The final logs contain no warnings or box diagnostics.

| File | SHA-256 |
| --- | --- |
| `time.tex` | `6810984397989fe1dd64a5b3e98db240fd5155b20ae73d1f2b9d3fdbe29d1a9f` |
| `time.pdf` | `2d0562679dc882c5509575c171c50d7002cfcea4f849a1fd7ecdb31cd05983bb` |
| `arxiv.tar.gz` | `f70285d3844cf11bce866f08187777c6297d46342bf912a9a2b971dc4952a9cc` |

## Contributions

Nazeeh Abdul-Hadi selected the problem, specified the known-law model, directed the two-choice investigation and required a uniform transfer, the shared dual correction, exact tests, independent review, formalization and a reproducible publication package. OpenAI Codex developed the arguments and implementations, wrote the manuscript, carried out the computations and conducted internal reviews in separate contexts. The article has not been submitted to arXiv or externally refereed.
