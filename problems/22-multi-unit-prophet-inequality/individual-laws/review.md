# Verification of the comparisons of individual laws

## Scope

Both horizons use independent nonnegative observations of a known law with finite positive mean. The shorter input and longer output are paired by additional constraints. A reversal has the direction $V_{k,N}(G)/P_{k,N}(G)>V_{k,n}(F)/P_{k,n}(F)$. Even the simultaneous statement concerns only the eligible outputs for one input. The unrestricted infima in [ORdős 58](https://github.com/ordos-problems/ordos-problems.github.io/blob/3725a069dd8646288b92a6d29604a254f77c74fc/api/problems/kunit-prophet-iid-monotonicity-in-T.json) can be compared by the [separate deletion proof](../monotonicity/).

The [earlier classification](../layer-matching/) imposes equality of the prophet counts at every reward height. Here only the expected top-$k$ sums are matched, with an additional affine bound on the integrated quantile. The family of eligible outputs contains a three-point law. The second transformation was already given in the [odds notes](../extremal/beta-potentials/odds-transport/) with an [asymptotic obstruction](../extremal/beta-potentials/odds-transport/asymptotic.md) for a fixed body mass and capacity fraction bounded away from it. The paper gives a uniform expansion and locates the change of sign as both fractions approach one.

## Arithmetic and review

* [ordinary.py](anc/ordinary.py) checks all 220 triples $1\le k<n<N\le12$. Each test integrates the two transported hinges against the longer beta density by polynomial integration, checks their values against the short binomial counts, computes the short optimum and evaluates a concrete longer policy. [Record](verified/ordinary.txt)
* [balanced.py](anc/balanced.py) uses a binomial recurrence and a 72-step isolation of the unique stationary point. It applies the perturbation bound to the actual three-point input and the output of the transformation. [Record](verified/balanced.txt)
* [recompute.py](audit/recompute.py) reads the printed table. It counts excess failures for the ordinary body and surplus successes for the rare reward. It bisects in acceptance probability for 96 steps and bounds the two factors in the objective separately. The [result](verified/recompute.txt) agrees at all 20 outward-rounded endpoints.

Three fresh Codex readings checked the simultaneous comparison, the transition argument, finite arithmetic and the relation to the Lean statements. Two readers identified the need for an explicit positive capacity, since the reward gain fails and the ratios are undefined at $k=0$. The manuscript now specifies $1\le k$ at the outset. The abstract distinguishes the real center from the integer rejections and specifies bounded offsets separated from zero. Only the exact computations are used to justify the ten numerical comparisons.

## Formal verification and publication files

The [direct application](anc/Check.lean) uses the expectation of the maximum over $k$-element subsets and the supremum over measurable decisions with a fixed independent seed. It proves that for each triple $1\le k<n<N$ and each positive radius, an input of the specified form exists below that radius. There is a three-point output. Every eligible output has online reward larger by at least the stated positive amount and has a strictly larger ratio. No law transformation calibrated on that input family can decrease all the individual ratios. The quantifier is existence below every radius. The uniform first-order expansion, the stronger assertion for all sufficiently small perturbations, beta transformations and second sign theorem are mathematical arguments in the paper.

The initial direct check caught a name collision in the proof of `direct_reversal`. The application now calls `CurveTransfer.actual` explicitly. The change leaves the statement and the imported theorem intact. Lean 4.19.0 supplied [67 axiom reports](verified/lean.txt) with only propositional extensionality, classical choice and quotient soundness allowed. The [checker](anc/verify.sh) binds the direct statements to a SHA-256 digest. [Nine negative tests](verified/pin.txt) include omitting or substituting each required theorem and modifying the file while preserving all report names.

The [source archive](arxiv.tar.gz) contains 91 files including 82 local Lean modules. The [manifest](audit/lean.sha256) covers the imported sources and project configuration. Regenerating the archive gives identical bytes. Two clean extractions with three passes of pdfLaTeX per build and shell escape disabled produced identical 13-page PDFs without final warnings or box diagnostics. Each rendered page was inspected.

| File | SHA-256 |
| --- | --- |
| `transport.tex` | `4ca31c0c0e50ba6c49347660eb5c3828edb8806de43b70c1e606acef7f4095c8` |
| `transport.pdf` | `88574a557742e43048090b09dc2d5f4e0289a8c3fe986f4e0fa5deba13b32a5d` |
| `arxiv.tar.gz` | `c33bbdfe6450c45100218896df0cc6e1c3bf17385e6e3307d77724d133e8898f` |

## Contributions

Nazeeh Abdul-Hadi selected the problem, specified the known-law model, directed the two-choice investigation and required a uniform transfer, the shared dual correction, exact tests, independent review, formalization and a reproducible publication package. OpenAI Codex developed the arguments and implementations, wrote the manuscript, carried out the computations and conducted internal reviews in separate contexts. The article has not been submitted to arXiv or externally refereed.
