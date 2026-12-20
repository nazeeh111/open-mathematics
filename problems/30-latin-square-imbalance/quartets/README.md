# Four rows in Latin squares of minimum imbalance

[PDF](quartets.pdf) · [LaTeX](quartets.tex) · [Source archive](quartets-arxiv.zip) · [Parent problem](../)

**Partial result.** Call four rows balanced if each symbol occurs twice in each half of the columns among these rows. At even eligible orders at least 64, two distinct balanced quartets in an attaining square share at most one row. Each row belongs to at most two. This applies to arbitrary Latin squares.

In an abelian translation square any balanced quartet must be a coset of order four. The two halves together must have just one exceptional four-rank block, with a crossing or a nested pairing. At cyclic order 88 a crossing requires seven quotient shifts with the neighbor difference equal to two, including shift 11 modulo 22. Nesting requires fourteen with odd difference. The definitions and calculation are on pages 3–4.

**Gap.** There is no proof that balanced quartets must occur. Neither surviving pairing is known here to yield attainment. No eligible order is excluded. The first gap in the [saved certificates](../checks/attainment.py) remains 88.

## Reproduction

Run `python3 -B check.py` in this directory. The script reads the existing Lean certificate data, checks even orders, enumerates attaining cyclic layouts at 4 and 10 with the minimum fixed at zero and reversal removed, and tests the lift identity on permutations at orders 8, 12, 16, 28, 64 and 88. It checks every residue case. The order-four layouts have a balanced quartet. None of the 208 normalized layouts at ten does. For the original data and construction credits see [prior work](../#prior-work-and-credit).

Extract the ZIP in a fresh directory and run `pdflatex -no-shell-escape -halt-on-error quartets.tex` three times. All four pages were visually inspected. Independent Codex review caught the residue-four exception in the crossing calculation and checked the corrected counts. The general proofs are written arguments.

## Lean 4 coverage

With Lean 4.19.0 run `lean --stdin < Quartets.lean` and `lean --stdin < Residues.lean`. Both import only Init. The first checks the six-distance identity and the final numerical contradiction from the bounds on the number of same-side symbols. The second checks the crossing and nested residue formulas from the lift congruence and the count constraints. All four declarations report only propext and Quot.sound. The matching, incidence, group action and lift arguments that supply the hypotheses are outside these files.
