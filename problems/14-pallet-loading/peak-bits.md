# A grid certificate in 3,177 bits

On the [example board](board-26.json), 26 rectangles describe all $2\,258\,328\,796\,832$ tiles at once. The [bit string](peak-26.bits) uses 3,177 binary digits. Its first five digits, `11010`, say that there are 26 records. The remaining records describe the outer boxes of rectangular grids. The verifier checks at most 325 pairs of boxes.

[The proof](lean/peak-proof.md) explains why one more tile cannot fit. The equivalence between geometric feasibility and acceptance of some certificate of this form holds for every board in that family, even with a common change of scale and leftover wall lengths.

## Read the certificate

Use physical pallet dimensions $A,B$, tile sides $a,b$, and count $n$, all positive integers. A field is written most significant bit first, with leading zeros as necessary. Write $\ell(x)=\lfloor\log_2 x\rfloor+1$.

| Field | Binary digits | Meaning |
| --- | ---: | --- |
| Header | 5 | Number $k$ of grids, at most 26 |
| $x$ | $\ell(A)$ | Left edge |
| $y$ | $\ell(B)$ | Bottom edge |
| $w$ | $\ell(A)$ | Width of this entire grid |
| $h$ | $\ell(B)$ | Height of this entire grid |

Only the header appears once. Repeat the four coordinate fields exactly $k$ times. Read an unbroken string with no padding at the end. Its length is

$$
   5+2k(\ell(A)+\ell(B)) \,\le\, 5+52(\ell(A)+\ell(B)).
$$

The file uses one ASCII character per binary digit for easy inspection. The count above measures the number of binary digits in the certificate. The text file occupies 3,177 bytes.

For each grid require $x+w\le A,\ y+h\le B$. Either $a\mid w,\ b\mid h$ or $b\mid w,\ a\mid h$. Check that every pair is separated along at least one axis. A shared boundary is allowed. Finally require $\sum wh\ge nab$. These operations use polynomial bit time. There are at most 26 products in the sum, and the bit lengths of all intermediate values are at most a constant times the total input length. No operation iterates over the pallet cells or the individual tiles.

**Soundness on arbitrary boards.** Each accepted box subdivides into a grid in one of the two admissible orientations. Empty boxes contribute zero. The separated grids supply at least $n$ tiles. Drop any excess.

**Completeness on the stated family.** Divide lengths by $g=\gcd(a,b)$, rounding the walls down. Order both pairs by size. Call the larger tile side $b'$, larger wall $W$ and smaller wall $H$. Require short side 19 and

$$
 b'=19d+2,\quad W=Qb'-30,\quad H=15b'-7,\quad
 d\ge3,\quad Q\ge128,\quad Q\equiv14\pmod{19}.
$$

Then $d=\lfloor b'/19\rfloor$ and $Q=\lfloor(W+30)/b'\rfloor$, so the reader can check the family directly. The optimum is $\lfloor WH/(19b')\rfloor-1$. A single layout of 26 grids works for every smaller request as well. Multiply the four geometric fields by $g$ when returning from normalized to physical units. Transpose if necessary. Completeness for unrestricted boards remains open.

## Replay from this directory

```python
from pathlib import Path
from peak_binary import decide, verify, witness

board = (2860598462502, 411563, 19, 27438)
count = 2258328796832
bits = Path("peak-26.bits").read_text()
assert len(bits) == 3177
assert bits == witness(*board, count)
assert verify(*board, count, bits)
assert not verify(*board, count + 1, bits)
assert decide(*board, count) is True
assert decide(*board, count + 1) is False
```

Failure of a particular witness only rules out that witness. The last line uses the independent upper proof. The arithmetic reader returns `None` outside the family.

Run `python3 -B -m unittest -v test_peak_binary` for malformed inputs, 21,240 comparisons with explicit small packings and 240 family cases including transposition and nonzero wall remainders. The large cases use $d$ up to $2^{4096}+9$ and $Q$ up to $128+19\cdot 2^{2048}$.

From the Lean project directory, after `lake build`, run `lake env lean -DwarningAsError=true "$PWD/PeakReplay.lean"`. This executes seven checks including acceptance of the 3,177 digits for the lower count and rejection for the next count, as well as deliberate corruptions of the header and length. The guards are executable tests. The theorems below hold independently of these tests.

## Formal scope

[PeakReader](lean/PeakReader.lean) proves recognition and correctness of the arithmetic decision as an optional Boolean on the original five inputs. [PeakBinary](lean/PeakBinary.lean) verifies the four fields and the five-bit header and proves the linear bit bound. [PeakFields](lean/PeakFields.lean) and [PeakStream](lean/PeakStream.lean) prove that parsing and writing are inverse operations on complete messages, with no trailing bits. They establish soundness of acceptance on all boards and completeness within the family. [PeakDecision](lean/PeakDecision.lean) relates accepted strings to the result returned by the arithmetic reader. For the example board its `requested_iff` proves that a certificate of at most 3,177 bits exists exactly for counts up to 2,258,328,796,832. Its `no_word` excludes every bit string at the higher count, regardless of length. These are mathematical theorems for Lean implementations. Polynomial running time follows from the operation counts above. The Python implementation and its file handling are tested separately.
