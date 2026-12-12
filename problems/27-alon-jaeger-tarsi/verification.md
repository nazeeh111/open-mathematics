# Verification and status, 11 December 2026

The [preprint](fifteen.pdf) and [LaTeX source](fifteen.tex) prove a bounded result. For every dimension through fifteen and every finite field with at least four elements, each invertible matrix admits an input and output with every coordinate nonzero. Dimension zero is vacuous. No resolution in unbounded dimension or counterexample is claimed. The [rank argument](small-covers/distance.md) gives the new step over F₅.

## Preprint and offline replay

[Nowhere-zero vectors in dimension fifteen](fifteen.pdf) by Nazeeh Abdul-Hadi uses a simultaneous induction. The rank-ten list theorem and the proper-flat argument supply distance eight at orders thirteen and fourteen. This replaces the old signature enumeration in the paper. [The paper verifier](paper_check.py) uses the earlier multipliers with the new support bounds, so several lower numerators differ from the historical replay below. It also checks the short-relation bounds without the private-witness estimates.

The [arXiv source archive](fifteen-arxiv.zip) has one top-level amsart source and an anc directory containing the certificate data, Python verifiers, Lean sources and replay instructions. The PDF is distributed separately. From this directory regenerate and test with TeX Live, Python 3.11+ and a fresh output directory.

```sh
set -e
python3 package_preprint.py
mkdir clean-preprint
unzip -q fifteen-arxiv.zip -d clean-preprint
cd clean-preprint
export SOURCE_DATE_EPOCH=1796947200 FORCE_SOURCE_DATE=1
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode fifteen.tex
done
cd anc
python3 paper_check.py
python3 dimension15/moments.py
```

The published PDF was built directly from a fresh extraction with pdfTeX 1.40.29, TeX Live 2026. The final pass had no warnings or overfull or underfull boxes. All sixteen pages were rendered and inspected. Both Python checks and the optional Lean replay below were run from the extracted files. These are local build and proof checks. No submission to arXiv has been made.

## Earlier proof and historical replay

The starting point was [the public project](https://github.com/nazeeh111/open-mathematics/tree/3b867f2569cab5c52eceacbe90203feff48641af/problems/27-alon-jaeger-tarsi). A separate local December 3 development already excluded rank nine by splitting twenty positions into seven and thirteen. Its two integer certificates replayed. The new proof uses the idea of keeping whole cosets from that development, improves evaluation distance, and independently excludes rank nine by ordinary weights before splitting twenty-two positions. It needs no unpublished rank-nine lemma or certificate.

For a replay from this folder use Python 3.11 or later and a C++17 compiler. The checks do not need a floating-point solver.

```sh
set -e
python3 split_certificate.py
python3 verify_split.py
mkdir -p dimension14/.replay
c++ -O3 -std=c++17 dimension13/forests.cpp -o dimension14/.replay/forests
dimension14/.replay/forests > dimension14/.replay/charts.txt
python3 dimension13/chart_filter.py dimension14/.replay/charts.txt > dimension14/.replay/sig13.json
python3 dimension13/verify13.py dimension13/n13.json dimension14/.replay/sig13.json
python3 dimension14/full_filter.py dimension14/.replay/charts.txt > dimension14/.replay/single.json
python3 dimension14/verify_cross14.py dimension14/cert14-one.json dimension14/.replay/single.json
python3 dimension14/verify_cross14.py dimension15/n15-five.json dimension14/.replay/single.json five
python3 dimension14/verify_cross14.py dimension15/n15-mixed.json dimension14/.replay/single.json mixed
python3 dimension14/check15.py dimension15/feasible_line15.json
python3 dimension15/check_local_caps.py dimension15/feasible_line15.json
python3 dimension15/moments.py
(cd small-covers && for f in arc ten_cover check_private check_short_relations check_six check_terminal seven_cosets check_distance audit_distance; do python3 "$f.py"; done)
python3 dimension14/verify_cross14.py dimension16/n16-8-5.json dimension14/.replay/single.json order16-five
python3 dimension14/verify_cross14.py dimension16/n16-8-6.json dimension14/.replay/single.json order16-six
```

The order-fourteen replay gave the closure sequences 637 → 2 → 2 and 2383 → 1 → 1. The order-fifteen table passes the 354 occupancy checks but fails both covariance tests described [here](dimension15/README.md). The three decisive numerators and their scales are in [the proof](small-covers/distance.md).

Two fresh-context Codex reviews examined the geometric implications and the new arithmetic separately. The [second implementation](small-covers/audit_distance.py) multiplies linear factors for the Krawtchouk coefficients and partitions all 78,125 local words for each of three slopes, obtaining 29 histograms with the same frequencies. It reproduces the three numerators. It also gives a stronger last bound if the origin coset is fixed twice. A separate review checked the order-sixteen reductions and the larger-prime argument. These reviews assume the earlier geometric results. They do not constitute external peer review.

## Lean 4.19.0

From the lean directory, with this version of lean on PATH, use the following commands.

```sh
export LEAN_PATH=.
python3 emit_fifteen.py | cmp - FifteenWeights.lean
lean -DwarningAsError=true -o FifteenWeights.olean FifteenWeights.lean
lean -DwarningAsError=true -o Fifteen.olean Fifteen.lean
lean -DwarningAsError=true CheckFifteen.lean
```

[The kernel calculation](lean/Fifteen.lean) recomputes the Krawtchouk columns, residuals and bounds. The three equality proofs report no axioms. [Independent callers](lean/CheckFifteen.lean) check the critical inequalities. The [emitter](lean/emit_fifteen.py) imports the signed multipliers and the Python-generated set of histograms as data. Exhaustiveness of that set, the geometry, and the deduction from matrix hypotheses to these finite systems have no end-to-end Lean proof here. The order-sixteen bounds are checked in Python. The source archive includes this Lean replay in anc/lean.

## Scope of the literature search

* [Alon and Tarsi](https://web.math.princeton.edu/~nalon/PDFS/Publications/A%20nowhere-zero%20point%20in%20linear%20mappings.pdf) cover nonprime fields. [Nagy and Pach](https://ems.press/journals/jems/articles/14298707) cover primes above 61 except 79. Their [April note](https://arxiv.org/abs/2604.26320) gives a sufficient group-ring conjecture. [Zeng, Liu and Ratnavelu](https://www.preprints.org/manuscript/202608.1194) state the endpoint improvement to Yu’s prime-field bound.
* The [TCSExam problem](https://moonshotai.github.io/TCSExam/tasks/alon-jaeger-tarsi/?filter=open), [Left to Solve proof thread](https://lefttosolve.com/p/opg-a-nowhere-zero-point-in-a-linear-mapping) and [ProofAtlas public discussion](https://www.proofatlas.ai/collaboration/alon-jaeger-tarsi-conjecture/) did not supply a full solution. The [SII MathRSI study](https://github.com/lisresearchgroup/math-rsi/tree/8db0fda3c6357d7e6d132e1a67956b36a8d7ba2d/case-studies/ajt) reports results through dimension thirteen, including affine avoidance, and symmetric matrices through 27. Its public account distinguishes the paper and formal scopes.
* Searches for the conjecture name, nowhere-zero mappings, prime-field proofs, dimension fifteen and Lean variants across papers, public discussions and GitHub found no verified prior full resolution or matching dimension-fifteen proof. Search coverage is incomplete. No priority claim is made.

Nazeeh Abdul-Hadi selected the problem and directed the continuation from the dimension-fourteen theorem, the two remaining ranks and the rational realizability question. OpenAI Codex carried out the new derivations, calculations, Lean arithmetic, writing and bounded independent reviews. The next F₅ obstruction is [one-extra-form failure at rank thirteen or fourteen](dimension16/README.md). The [larger-prime argument](prime-descent.md) constrains a stronger blocking problem and leaves the unbounded AJT question open.
