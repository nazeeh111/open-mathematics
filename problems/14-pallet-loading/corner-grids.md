# Four homogeneous grids in pallet loading

A grid is a rectangle filled by columns and rows of one tile orientation. The [paper](corner-grids.pdf) proves a normal form for **all** packings with at most four grids, allowing real translations and independent rotations. A maximum exists with the grids at the corners and alternating orientations. The opposite grids can have different dimensions.

The [solver](corner_grids.py) computes the restricted maximum for the original positive binary inputs. The number of arithmetic operations is at most fourth order in the bit length of the larger tile side. For consecutive tile lengths the paper reduces the search to 392 choices. No loop over the tiles or the board is needed. The [source](corner-grids.tex) is also available as a [single-file archive](corner-grids-arxiv.tar.gz).

## Reading a result

The board comes first, followed by the two tile sides. A record has six integers giving left and bottom coordinates, tile width and height, and the numbers of columns and rows. The verifier checks the original units.

~~~python
from corner_grids import solve, certificate, encode, verify, verify_bits
from audit_corner_grids import family

board = (41, 41, 4, 5)
count, grids = solve(*board)
assert count == 83 and verify(*board, count, grids)
word = encode(*board, 83)
assert len(word) == 78 and verify_bits(*board, 83, word)
assert not verify_bits(*board, 84, word)
assert certificate(*board, 84) is None

W, H, a, b, four, unrestricted, eight_grids = family(2, 2, 4, 1, 1)
assert (W, H, a, b) == board and (four, unrestricted) == (83, 84)
assert len(eight_grids) == 8
~~~

Failure to find four grids for 84 leaves the unrestricted decision open to other methods. Here eight grids attain 84, as Figure 1 shows. More generally, on a square of side $2ab+d$ with $a=4d$ and $b=a+1$, the best four grids lose exactly $d$ tiles. Theorem 5.1 gives the full formula when both walls exceed multiples of $ab$ by positive remainders below $a$, with both multiples at least two. [The family helper](audit_corner_grids.py) returns all eight grids in original units.

## Certificate scope

A positive capacity certificate permits deleting surplus tiles. It does not promise the remaining tiles still form four complete grids. The [example word](corner-83.bits) starts with a three-bit record count. For each record the coordinates, turn bit and repetition counts follow in that order. All integer fields other than the header and turn bit use the bit length of the larger wall, most significant bit first. The reader rejects invalid lengths, zero counts, overlap and containment failures. It uses integer arithmetic on at most four records without invoking the optimizer.

For 1189 by 841 and 37 by 26, four grids hold at most 1036. The finite replay checks both orientations by scanning 761,277 count quadruples for this one reference case. Friedrich obtained 1038 in the unrestricted problem. [1038 A10s Fit into One A0](https://doi.org/10.4230/LIPIcs.FUN.2026.18)

## Replaying the checks

Run the commands from this directory with Python 3.

~~~bash
python3 -B test_corner_grids.py -v
python3 -B audit_corner_grids.py
~~~

The [tests](test_corner_grids.py) cover both axes, scaling, malformed words and long certificates. The [audit](audit_corner_grids.py) checks the formula by solving the packing problem, verifies the eight-grid witnesses and compares the arithmetic with direct enumeration. On small boards a separate search joins compatible filled rectangles at arbitrary integral positions. It checks the normal form independently of the assumption that the grids can be moved to corners.

Nazeeh Abdul-Hadi chose the problem and directed the investigation, verification and presentation. OpenAI Codex developed the arguments, text, figures and programs. The mathematical results in this paper have written proofs. The [Lean word theorem](lean/README.md#the-four-grid-word) verifies the bit format, its equivalence to grid certificates and its real-packing soundness. It does not formalize the four-grid optimization or its loss. The unrestricted [TOPP 55](https://topp.openproblem.net/p55) question about polynomial-bit certificates remains open.

