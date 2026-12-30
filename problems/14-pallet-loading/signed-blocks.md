# Alternating signs across a block of pallet columns

[Paper with five figures](signed-blocks.pdf) · [LaTeX](signed-blocks.tex) · [Source-only archive](signed-blocks-arxiv.tar.gz) · [Reader](signed_blocks.py) · [183-bit word](signed-1605.bits)

**Exactly 1,605** tiles of size 55 × 61 fit in a 7,474 × 721 pallet. The area permits 1,606 with 624 square units left. Figure 1 and the opening table exhibit four grids for the attainable count. The exclusion allows arbitrary real positions and an independent quarter turn for each tile.

## Two counts on the same columns

Suppose the extra tile did fit. The column counts would force a run of columns of length one more than a multiple of 55. Number these columns starting at zero. A vertical tile wholly inside this run covers every residue modulo 55 exactly once. The tile contributes zero when the signs on those residues balance.

The proof places alternating plus and minus signs on selected residues. The vertical tiles force a signed count of at least **8**. For the very same count, grouping the starts of horizontal tiles cancels all but three contributions. Each is at most 2, giving the incompatible upper bound **6**. Figures 2 and 3 show how to place the signs and which intervals of starts cancel.

The earlier [multiple winding test](wide-windings.tex) uses the possible turns around a circle of column residues. For the opening example the necessary comparison there is 8 against 8. The new bound uses the order of columns within one physical block.

## A whole interval of exclusions

Section 9 allows some exceptional columns where the exact sample counts are lost. The signs move away from those columns. Corollary 9.3 gives a family with exponentially many possible extra turns and exponentially many width classes on which the proof still determines the optimum.

All four examples below use a pallet of height 90,963 and tiles of size 5,032 × 5,419. Each maximum is one below the area bound. The last column is the excess at that bound. It measures the waste left after subtracting the product of the two wall deficits and dividing by the long tile side.

| Pallet width | Maximum | Excess |
| ---: | ---: | ---: |
| 258,511,653 | 862,352 | 5 |
| 258,441,206 | 862,117 | 6 |
| 258,370,759 | 861,882 | 7 |
| 258,300,312 | 861,647 | 8 |

## Replay in original units

Run the following block in `problems/14-pallet-loading` with Python 3.10 or later. The only project dependency of the [reader](signed_blocks.py) is the modular minimum in [central_hits.py](central_hits.py).

```python
from pathlib import Path
import signed_blocks as sb

board = (7474, 721, 55, 61)
word = Path("signed-1605.bits").read_text(encoding="ascii")
assert len(word) == 183 and word == sb.encode(*board)
assert sb.verify_bits(*board, 1605, word)
assert not sb.verify_bits(*board, 1606, word)

for data, maximum in (
    (board, 1605),
    ((258511653, 90963, 5032, 5419), 862352),
    ((258441206, 90963, 5032, 5419), 862117),
    ((258370759, 90963, 5032, 5419), 861882),
    ((258300312, 90963, 5032, 5419), 861647),
):
    p = sb.bounds(*data)
    assert p is not None and p.exact
    assert p.lower == maximum == p.upper
    assert sb.decide(*data, maximum) is True
    assert sb.decide(*data, maximum + 1) is False
    assert sb.verify_bits(*data, maximum, sb.encode(*data))
    print(maximum, p.slots, p.grid_at(0), p.grid_at(p.slots - 1))
```

The four inputs are the original pallet width and height followed by the tile sides. The count, when supplied, is the fifth input. All are positive integers. Both pallet orders are tested after dividing by the tile sides’ greatest common divisor and rounding the scaled walls down. Flooring the corresponding lower coordinates preserves every separation because the scaled tile sides are integers.

- `bounds` returns a record or `None`. Its `lower` and `upper` bound the maximum. A zero lower bound means the construction did not apply. The `extra` field gives the additional excess excluded using Section 9.
- `decide` returns `True`, `False` or `None`. The last means the request remains undecided by these tests.
- `encode` gives a canonical affirmative word when the indexed construction applies. The file uses one ASCII character per bit with no newline. The word has fourteen fixed-width unsigned fields and a final bit for the order of the walls. `verify_bits` checks it against all five original inputs. Failed verification rejects the proposed word.
- `p.grid_at(i)` reads slot number `i` starting at zero. A nonempty slot gives the lower left corner, tile width and height, and counts of columns and rows. An empty final stack gives `None`. Figure 4 shows the exchanges that generate this layout. In the opening example this gives a second packing, with nine slots.

The number of slots can be exponential in the input length. Verification recomputes the parameters of the construction and its count without listing the slots. Each accepted word is sound. When the two bounds agree, a word is accepted exactly when the request is feasible, since an excess of tiles can be discarded. The general certificate problem in [TOPP 55](https://topp.openproblem.net/p55) remains open.

## Reproduce the checks

```sh
python3 -B -m unittest -v test_signed_blocks
python3 -B audit_signed_blocks.py
```

The [tests](test_signed_blocks.py) include scaled and exchanged inputs, every one-bit change in the opening word, the two infinite families and malformed records. The [audit](audit_signed_blocks.py) tests sign placement, exceptional columns, residue positions, indexed access, individual tiles in small examples and the arithmetic search for the last admissible excess. Its simulated exceptional columns check the local indexing calculations. The exclusion itself is proved in the paper.

For the PDF, extract the archive into an empty directory and run `pdflatex -no-shell-escape -halt-on-error signed-blocks.tex` three times there. The single source contains the vector figures and bibliography.

Nazeeh Abdul-Hadi chose the problem, directed the investigation and specified the verification and presentation requirements. OpenAI Codex developed the mathematics, text, figures and replay software. The general signed count and its extension are written proofs with computational checks. They have no Lean verification here.
