# Marked contacts, verification and open cases

The [preprint](marked-contacts.pdf) gives written proofs of Theorems 1.1, 1.2 and 5.1. These are partial results on [TOPP 29](https://topp.openproblem.net/p29). Nazeeh Abdul-Hadi specified the unrestricted problem, required all admissible subdivisions to be excluded for a negative answer, and directed the investigation toward marked contacts and exact geometric splicing. OpenAI Codex developed the proofs and checks and drafted the manuscript. This work makes no priority claim.

## Reproduction

From the problem directory, Python 3.10 or later with assertions enabled suffices for the following checks.

```sh
python3 gluing/seam.py
python3 gluing/check.py
python3 simple/check.py
python3 two-plane-join.py
python3 descent/four-spoke.py
python3 simple/check_girth.py
python3 simple/check_marked.py
```

The new [constructor](simple/marked.py) takes true cyclic facet lists and a proposed apex. Its marked search returns a cone or reports that the prescribed cone contacts are infeasible. It uses exhaustive forest backtracking, which can be exponential. The [checker](simple/check_marked.py) independently enumerates triangle orders on the small simplicial disks. It obtains 3 of 3 pairs for the triangular section and 4 of 6 for each of two quadrilateral sections. For the failed pair on the seven-point example, it checks the five-cell repair directly against the input. It tests distinctness, contact and successive shared triples, positive absolute determinants, equality with the hull volume and pairwise compatibility by exact affine circuits. The 24- and 40-vertex tests validate supporting planes, polygon subdivisions, volume and adjacency for 34 and 66 cells respectively. The checks do not enumerate arbitrary hulls.

In `lean/` use the pinned Lean 4.19.0 toolchain.

```sh
lean -DwarningAsError=true MarkedContacts.lean
lean FourSpoke.lean
lean Cycle84.lean
```

[MarkedContacts.lean](lean/MarkedContacts.lean) checks the exact five-cell order, endpoint triples, distinctness, range and absolute normalized volumes 8, 4, 8, 4, 8 by kernel reduction with no axioms. It also proves the degree equality and rim-count bounds from tightness using standard Lean foundations. An independent import accepted these types and rejected changing the middle volume to 7. The earlier local routing and 84-vertex cycle checks also passed. No proof uses a problem-specific axiom or an admission. The hull computation, the hard-pair theorem, its planar consequences, the global gluing and TOPP 29 itself are outside these formal checks.

## Independent review

Fresh-context Codex reviewers examined the marked disk and triangle-free proofs, the quadrilateral proof, and the apex reduction. The quadrilateral count now explicitly treats the single-edge tree before the end-block count, and the section is required to cut the interior. The apex argument now distinguishes true degree from induced degree. The seven-point repair also passed a separate determinant check. These bounded reviews do not amount to external peer review.

## Building the paper

The [archive](marked-contacts-arxiv.tar.gz) contains only [the source](marked-contacts.tex). It uses standard TeX Live packages and embeds its bibliography. Run from a new directory with the archive in its parent.

```sh
tar -xzf ../marked-contacts-arxiv.tar.gz
for pass in 1 2 3; do
  pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape marked-contacts.tex || exit 1
done
```

The clean TeX Live 2026 build gave nine pages, with no unresolved references, overfull or underfull boxes. Every rendered page was inspected. No arXiv submission was made.

## Remaining obstruction

At an inner vertex of degree at least five the two available forest capacities can sum to less than its induced degree. Even separate small degree components can pose a geometric problem if a section side is a diagonal of a base facet and the next apex lies on its plane. A cone over the affected base triangle is then flat. A general solution needs a new construction for such cases or a verified exclusion over all subdivisions of a realized hull. The [two rejected cone pairs](gluing/four-rim.md) illustrate how much weaker an exclusion for a fixed apex would be.
