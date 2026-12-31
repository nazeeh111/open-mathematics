# Short strips for pallet loading

The manuscript treats the negative first vertical sign after the shorter signs have been named positive. Write \(bh-a\ell=s\in\{1,-1\}\), with \(2h<a\), \(2\ell<b\), and set \(m=\lfloor th/a\rfloor\), \(e=s\eta\). The wall convention is \(W\equiv\eta\pmod a\), \(H\equiv-\theta\pmod b\), with \(s\theta=-1\). Both walls must have filling sums. The counts \(p,q\) are their respective numbers of such sums minus one.

For \(1\le t=WH\bmod(ab)\le\min(a,b)-2\), \(p\ge2m+2\) and \(q\ge1\), the area count fits unless \(q=1\) and the row test in Theorem 2.1 fails. Failure at \(q=1\) excludes every width in the progression. For smaller \(p\), the table of construction widths still gives affirmative cases. A larger construction width by itself does not exclude a smaller packing.

## Reader

Use Python 3.10 or newer. The implementation uses the standard library.

```python
from short_strips import Strip, MissingRow

board = Strip.from_board(1087, 638, 17, 13)
assert board.count == 3138
assert board.tile(0) == (0, 0, 17, 13)
assert board.tile(board.count-1)[2:] == (17, 13)

try:
    Strip.from_board(1087, 417, 17, 13)
except MissingRow:
    pass
else:
    raise AssertionError("Height obstruction missed")
```

The four arguments are reduced dimensions in the order of the theorem. A tile index starts at zero. Its record gives the lower left coordinates, width and height. The method raises `MissingRow` for an unavailable vacancy row in the stated family. Other `ValueError` results indicate an input outside the construction, including widths below its sufficient range. Such a result does not decide arbitrary packing feasibility.

## Verification

Run `python3 -B verify_short_strips.py` from this directory. The test independently forms walls using modular inverses and counts their filling sums. It enumerates eligible vacancy coordinates directly by their residues and minimum wall distances. For successful boards it expands the prescribed packets to physical grids, checks tile dimensions and area, and sweeps all grid rectangles for interior overlaps.

| Check | Result |
|---|---:|
| Ordered inputs with coprime tile sides from 3 through 30 | 18,200 |
| Required row missing at one height period | 3,688 |
| Physical packings checked | 14,512 |
| Rectangular arrays swept | 976,328 |
| Boards with an empty packet | 1,776 |
| Boards with added periods | 12,110 |
| Fully enumerated sample boards | 12 |
| Tile indices checked on these boards | 25,174 |

Four further combinations test direct index access with large binary parameters. They include a single packet with an exponential number of targets, lists with 160-bit lengths, and complete extra strips whose total packing has a 770-bit tile count. These tests check selected positions only.

## Paper

The archive `short-strips-arxiv.tar.gz` has one member, `short-strips.tex`. It includes the vector figures and the bibliography. To rebuild the PDF, extract that file into an empty directory and run the following command three times there.

```sh
pdflatex -no-shell-escape -file-line-error -halt-on-error -interaction=nonstopmode short-strips.tex
```

The paper gives sufficient widths. It makes no claim of sharpness for the first attainable width or a decision for unrestricted pallet loading.
