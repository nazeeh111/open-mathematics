# Exact widths from repeated bands

[Paper](repeated-bands.pdf) · [LaTeX](repeated-bands.tex) · [Source archive](repeated-bands-arxiv.tar.gz) · [Reader](band_repeats.py)

**Will 8,774 tiles of size 301 × 326 fit in 160,417 × 5,367?** No. The area test allows 515 unused squares. The width still needs one more unit. At width 160,418 a certificate of 91 bits describes the packing.

The obstruction holds for arbitrary real translations of independently rotated tiles. It also applies to finite lists of placements carrying nonnegative weights with total load at most one almost everywhere. A positive answer is realized by actual tiles.

## Reading a certificate

Run the following with Python 3.10 or later from this directory.

~~~python
import band_repeats as bands

small = 160417, 5367, 301, 326, 8774
large = 160418, 5367, 301, 326, 8774
assert bands.decide(*small).fits is False
answer = bands.decide(*large)
assert answer.fits and bands.verify(*large, answer.witness)
bits = bands.encode(*large, answer.witness)
assert len(bits) == 91
plan = bands.read(*large, bits)
assert plan == answer.witness
print(plan.tile(8773))
~~~

The input fields are the two pallet dimensions, the two tile lengths and the target count, all positive integers. The five fields suffice for recognition. The result of the decision is either a proven answer with a count bound or a witness, or the Python value `None` when these tests do not decide. A query at a zero-based address returns the left coordinate, bottom coordinate, width and height in the original units and axis order.

Each word contains `f` short packets and `s` tall packets. In the example seven short rows of 12 horizontal tiles and ten tall rows of 13 vertical tiles give a stack of 214. Use 41 stacks. The extra unit taken by each tall row is shared between different stacks. The reader never has to construct all these rows. It sums counts by diagonals and locates a row by binary search.

## Scope

With \(R=f-1\) and \(K=1+\lceil s/R\rceil\), put \(e=(K-1)R-s\) and \(J=f-Ke\). Here \(2\le f\le s\), \(0<s(b-a)<a\), \(e,J>0\) and \(\max(1,R-e-KJ)\) divides \(J\). Under these assumptions the rounded second bound of [the tall-row paper](tall-majority.tex) is attained at every count when \((e-1)\lceil C/h\rceil<R\) with \(C=(K-1)R-1\) and \(h=(K-1)e-1\). This criterion always holds for \(e\le K\). The more general test in Theorem 2.3 can apply at other individual counts. The calculation builds on the diagonal method in [the short-interval paper](short-covers.tex).

The exact width for the physical tile problem requires the additional row-price and height hypotheses of Theorem 2.5. Positive records can also be checked outside those hypotheses. In particular a surplus of tiles in the recorded layout is harmless because the verifier can keep just the requested prefix. No general complexity classification of [TOPP 55](https://topp.openproblem.net/p55) follows.

## Independent checks

~~~sh
python3 -B -m unittest -v test_band_repeats
python3 -B -u audit_band_repeats.py
~~~

The audit reconstructs the full multiplicity table in two directions from rank equalities, independently of the reader's diagonal-prefix formulas. It compares 41,095 packet offsets, tests 58,918 adjacent lane pairs with vertical overlap, checks all 187 packets of Figure 1 and sweeps every tile on the six example boards. The sweep covers 49,096 placements. The large cases query individual addresses in certificates with up to 4,593 bits in the target count. The proof applies to arbitrarily large inputs. These tests cover the implementation, and the repeated-band theorem has not been formalized in Lean.
