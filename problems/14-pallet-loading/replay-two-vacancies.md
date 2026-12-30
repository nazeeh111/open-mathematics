# Two vacant cells

[The paper](two-vacancies.pdf) distinguishes the total unused area from the set of cells left unused. Its [source](two-vacancies.tex) and [single-source archive](two-vacancies-arxiv.tar.gz) contain all four diagrams and the exact double and triple covers.

## When the vacancies can move

The five input integers are board width and height, tile width and height, and number of tiles. Quarter turns and real coordinates are allowed. The [constructor](two_deficit.py) divides lengths by the common divisor of the tile sides and rounds the walls down. It requires exactly two units of spare area on that normalized board. On that promise it returns either a packing of at most eleven grids or `None` if even a fractional packing of the requested weight is impossible. A request outside this promise raises `ValueError`.

For Python 3.10 or later, run the following from this directory.

```sh
python3 -B - <<'PY'
from two_deficit import check, two_deficit

for request in ((17, 16, 2, 3, 45),
                (14, 13, 3, 4, 15),
                (57, 66, 5, 4, 188),
                (20101, 20302, 100, 101, 40405)):
    grids = two_deficit(*request)
    if grids is None:
        print(request, 'impossible even fractionally')
    else:
        assert check(*request, grids)
        print(request, len(grids), 'grids', sum(g.nx*g.ny for g in grids), 'tiles')
PY
```

The first board uses 2 grids for 45 tiles. The second fails even with fractional placement weights. The third and fourth use eleven grids for 188 and 40,405 tiles respectively. Figure 3 shows why extending both walls in the third example adds no grids. A grid gives a lower left corner `x,y`, a tile width and height `w,h`, and the numbers `nx,ny` of columns and rows of tiles. The verifier checks containment, separation, tile dimensions and counts. It accepts at most eleven exact `Grid` records in a list or tuple, with ordinary Python integers in every field. It checks the packing itself. The caller separately checks the location of prescribed vacancies.

## When the vacancies stay put

The horizontal pair function returns at most eight grids, or `None` when the pair cannot be avoided by the requested number of tiles. It takes normalized board dimensions, coprime tile lengths and zero-based cell coordinates. The pair consists of the named cell and its neighbor to the right. For a vertical pair exchange the axes and transpose the returned grids. In Figure 4 both positions pass the modular tests. The first has an impossible odd flank.

```sh
python3 -B - <<'PY'
from two_deficit import check, horizontal_pair

assert horizontal_pair(28, 9, 2, 5, 13, 4) is None
gs = horizontal_pair(28, 9, 2, 5, 8, 4)
assert check(28, 9, 2, 5, 25, gs)
assert all(g.right <= 8 or g.x >= 10 or g.top <= 4 or g.y >= 5 for g in gs)
print(len(gs), 'grids')

extended = horizontal_pair(28, 19, 2, 5, 13, 4)
assert check(28, 19, 2, 5, 53, extended)
assert all(g.right <= 13 or g.x >= 15 or g.top <= 4 or g.y >= 5
           for g in extended)
print(len(extended), 'grids on the taller board')
PY
```

The second case uses four grids. The taller board exercises all four strip removals in Section 8 and uses eight grids. The function handles adjacent pairs. For the separated pair at (2,4) and (2,11) on the 17 by 16 board, the paper proves that only 44 ordinary tiles fit, although every multiplicity of at least two admits an exact cover. The audit below reads the placement counts directly from Table 1 and checks all cells.

## Checks

```sh
python3 -B audit_two_deficit.py
python3 -B audit_vacancy_words.py
```

The [standard library audit](audit_two_deficit.py) checks the multiple covers, the three panels in Figure 1 and the matching lower bounds in Figure 2. It compares the free decision with direct search on 496 inputs and the adjacent pair decision on 16,581 inputs. It also compares direct arithmetic tests against the constructor on 117,524 requests and verifies examples with tile counts up to 4,106 bits.

The audit reads the displayed grids in Figures 2 through 4 and checks the 85-tile and 188-tile constructions against the solver. It also rejects malformed records, including a subclass with a false extent. The bounds of eleven and eight refer to these constructions. The minimum possible numbers of grids remain open here.

The [word audit](audit_vacancy_words.py) tests the estimates in Section 3. For the stacked family with `k` prescribed vacancies, at least the ceiling of `(k-1)/30` tiles are lost relative to the area bound for the punctured board. This conclusion holds even for tiles crossing seams between copies. The finite tests cover every ternary word through length ten, all 1,682,898 changes of a single letter in these words, and 55,980 assignments of local blocks for two through six marked rows. The proof in the paper handles arbitrary lengths.

The [optional price check](audit_fractional_two.py) additionally needs NumPy and SciPy. Run it in a Python environment with those packages.

```sh
python3 -B audit_fractional_two.py
```

For the 126 negative free instances, 46 have no legal placement at all. For the other 80 the solver proposes cell prices. These are rounded to nonnegative integers and checked on every legal placement. If every legal placement has positive price and the whole board costs less than the target times the cheapest placement, even fractional weight equal to that target is impossible. Seven further tests exercise a tied residue calculation modulo three. These finite checks supplement the proof.

The constructor decides the promise at exactly two units. The unrestricted five-integer question remains open.
