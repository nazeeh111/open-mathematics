# Four grids and a sharper projection bound

[Paper with four figures](residue-windows.pdf) · [LaTeX](residue-windows.tex) · [Source-only archive](residue-windows-arxiv.tar.gz)

The 80,874 × 5,102 board has enough area for 5,475 tiles of sides 221 and 341. **Exactly 5,474 fit.** Figure 1 on page 2 shows how to pack them. The upper bound allows arbitrary real positions and either orientation for each tile.

| Board | Tile | Area bound | Exact maximum | Paper |
| --- | --- | ---: | ---: | --- |
| 80,874 × 5,102 | 221 × 341 | 5,475 | **5,474** | Theorem 1.1 |
| 269,720 × 9,396 | 407 × 628 | 9,915 | **9,914** | Corollary 10.2 |

## How four records prove a packing

Each row describes a full rectangular grid with a common tile orientation. Coordinates start at the lower left. In the first example these are the four records in the original units.

| Corner | Lower left | Tile width × height | Columns × rows | Count |
| --- | --- | --- | --- | ---: |
| Bottom left | (0, 0) | 341 × 221 | 9 × 3 | 27 |
| Bottom right | (3,082, 0) | 221 × 341 | 352 × 2 | 704 |
| Top right | (2,444, 682) | 341 × 221 | 230 × 20 | 4,600 |
| Top left | (0, 669) | 221 × 341 | 11 × 13 | 143 |

Multiply each tile dimension by its repetition count. Check that the resulting box lies on the pallet and that every pair of boxes separates on at least one axis. Touching edges are allowed. This takes at most six pair checks. The counts add to 5,474, so smaller requests follow by dropping tiles. None of the individual tiles needs to be generated.

Corollary 8.2 gives examples in which both normalized walls, both tile dimensions and the optimal count grow exponentially in the input length. The same four records still suffice, and each field takes at most linearly many bits.

## Why the next tile fails

A hypothetical packing at the area bound would give paths of projected intervals around a circle. A path has to use a certain number of unit steps in short intervals of positions called *windows*. The proof bounds how many times a path can go around the circle and uses this to count only the windows it can reach.

For the first board, in the case with nine paths, two turns allow only offsets 174 through 220. The paths need at least 9 × 18 = 162 units there and only 94 are available. When three or more turns are allowed, they can also use offsets 63 through 109. They now need at least 9 × 24 = 216 units, exceeding the supply of 188. Figures 2 and 3 show the arithmetic checks and the offsets. Sections 3–5 handle every case, including those in which no unit steps are available.

Section 9 uses the actual area remainder. If the normalized width falls short of a multiple of the long tile side by $D$, divide $kD$ by $a$ with remainder $\rho$. In the path argument of Section 4 use $M=a-\rho$ and $P=\lfloor M/k\rfloor$. An incomplete period can contribute additional windows. The second example in the table uses this test.

## Replay both examples

Run this block in `problems/14-pallet-loading` with Python 3.10 or later. The two readers use [central_hits.py](central_hits.py) and [thin.py](thin.py) from the same directory.

```python
import residue_windows as rw
import offset_windows as ow

for reader, board, n in (
    (rw, (80874, 5102, 221, 341), 5474),
    (ow, (269720, 9396, 407, 628), 9914),
):
    plan = reader.bounds(*board)
    assert plan is not None and plan.exact and plan.upper == n
    assert reader.decide(*board, n) is True
    assert reader.decide(*board, n + 1) is False
    assert reader.verify(*board, n, plan)
    assert not reader.verify(*board, n + 1, plan)
    records = reader.grids(*board)
    assert rw.verify_grids(*board, n, records)
    assert not rw.verify_grids(*board, n + 1, records)
    print(n, records)
```

The inputs are the four original positive integer lengths followed, when required, by the positive requested count. Both readers divide by the tile sides’ greatest common divisor, floor the scaled walls and try both wall orders. Rounding each lower coordinate down after scaling preserves separation by an integral tile side. Multiplication by the divisor takes any resulting packing back to the original pallet.

- [residue_windows.py](residue_windows.py) implements Theorems 2.1 and 8.1. The first concerns an upper bound and its attainment on sufficiently long boards. The second supplies four grids under additional divisibility conditions.
- [offset_windows.py](offset_windows.py) implements Theorem 9.1 and Proposition 10.1. Its `corners` routine is complete for the aligned pattern of Figure 4 at **exactly** the specified capacity, before dropping any tiles. A failed search excludes only that pattern at that capacity.
- `bounds` returns an arithmetic record or `None`. Its `upper` is a proved upper bound. The flag `exact` indicates that the reader also proves attainment. The affirmative verifier `verify` recomputes the record against the original input. The long-board proof uses the construction in [Interval selection and repeated exchanges](intervals.tex).
- `grids` returns original-unit records when the four-corner construction succeeds. The independent geometric check `rw.verify_grids` works for any board. Failure of this check rejects the submitted records. It does not exclude other packings.
- `decide` returns `True` for feasibility, `False` for impossibility and `None` for an inconclusive test. For example, `rw.decide(7522, 878, 19, 59, 5891)` returns `False`, while the request for 5,890 returns `None`.

## Checks and scope

```sh
python3 -B -m unittest -v test_residue_windows test_offset_windows
python3 -B audit_residue_windows.py
python3 -B audit_offset_windows.py
```

The [first audit](audit_residue_windows.py) checks the finite comparison rule, window positions, physical grids and examples of the long-board construction. The [second audit](audit_offset_windows.py) compares the floor-sum search with direct enumeration on small inputs and checks partial periods. Both expand selected small examples as a cross-check. Neither reader expands a packing to decide a request.

To rebuild the paper, extract the archive into an empty directory and run `pdflatex -no-shell-escape -halt-on-error residue-windows.tex` three times there. The one source file includes all figures and the bibliography.

Nazeeh Abdul-Hadi selected the problem, directed the investigation and set the verification and presentation requirements. OpenAI Codex developed the mathematics, text, figures and replay software. This paper gives written proofs and computational checks. Its general window criteria have no Lean verification here. Polynomial-bit certificates for unrestricted [TOPP 55](https://topp.openproblem.net/p55) remain open.
