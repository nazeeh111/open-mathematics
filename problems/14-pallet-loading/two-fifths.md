# A sharp two-fifths limit for binary pallet loading

[Paper](two-fifths.pdf) · [LaTeX](two-fifths.tex) · [Source archive](two-fifths-arxiv.tar.gz) · [Verifier and reader](two_fifths.py) · [Audit](audit_two_fifths.py)

At the short-step limit of two fifths, the sharp leading coefficient for the turn count divided by the product of the two period counts is **25/24**. Theorem 1.1 requires both period counts to grow and the normalized unit-wall and small-residual conditions in Section 1. It applies to both orientations and arbitrary real translations. The upper bound uses rounded gaps on rows and columns. The matching construction uses finite chains of boxes with explicit words on all four walls.

This establishes a sharp limit and a complete two-integer certificate for the constructed family. It leaves the general complexity question open.

## Use

From this directory, with Python 3.10 or later, run

```python
from two_fifths import Layout, verify, inspect, decide

layout = Layout(3, 1)
W, H, a, b, N = layout.instance
assert (W, H, a, b, N) == (4549796527, 4549797055, 13233, 13228, 118258264544)
assert verify(W, H, a, b, N, (3, 1))
assert not verify(W, H, a, b, N + 1, (3, 1))
first = layout.tile(0)
last = layout.tile(N - 1)

board = (7948651862341639, 7948651865126918, 2785282, 2785287)
assert inspect(*board)["excluded"]
assert decide(*board, 8144188697584481283) == "NO"
assert decide(*board, 8144188697584481282) == "YES"
```

The pair consists of the group size g, congruent to 3 modulo 15, and a positive group count R. The verifier recomputes the four lengths and checks the target. The reader returns lower-left coordinates followed by the physical width and height. For smaller targets read a prefix. Both verification and access use polynomial bit time. The separate decision test may return UNKNOWN at the area target. An inconclusive upper bound does not certify a packing.

## Reproduction

Run `python3 -B audit_two_fifths.py` with the adjacent repository files diagonal_packets.py and below_area.py, using the standard library. The audit checks a small actual construction through 219,876 physical grid envelopes, tests all corner changes on four examples, and compares arithmetic access with independently enumerated signed boxes, regions and cells. It also tests nonexpanding access with a 1,576-bit tile count. The separate upper-bound examples include 144 physical boards after scaling and transposition.

The source archive contains a single amsart file, four vector illustrations and an inline bibliography. Extract into an empty directory and run `pdflatex -no-shell-escape -halt-on-error two-fifths.tex` three times. The mathematical proofs and exact-arithmetic tests do not constitute a Lean formalization.
