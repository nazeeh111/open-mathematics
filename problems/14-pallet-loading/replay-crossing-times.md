# When crossing times rule out pallet packings

[Paper](crossing-times.pdf) · [TeX](crossing-times.tex) · [Single-source archive](crossing-times-arxiv.tar.gz)

**465,797 tiles of size 11,535 by 11,512 cannot fit on 173,221,086 by 357,079.** This remains true when placements may carry fractional weights. A system of paths would have to make 27 visits to three specified offsets when only 25 fit. Figure 1 shows the five possible visit times. Figure 2 starts from an ordinary packing of 176 tiles and constructs the paths.

The tests apply to a particular width and a height admitting only one sum of tile lengths. Equations (1)–(5) give the exact assumptions, including both residue products. The reader tries both pallet directions and both orders of the tile sides. It divides by the tile gcd and floors the walls. Every accepted layout gives positions in the original units.

## Run the reader

Use Python 3.10 or later in this directory. The only local dependencies of the reader are [thin.py](thin.py) and [reflected_crossings.py](reflected_crossings.py).

```sh
python3 -B - <<'PY'
from crossing_times import decide, verify

first = (173221086, 357079, 11535, 11512, 465797)
assert decide(*first) is False
assert decide(*first, fractional=True) is False

for args in ((204269043, 372139, 12013, 12001, 527277),
             (2505687314, 2253745, 43369, 43330, 3005132),
             (31127035, 349546, 4621, 4591, 512860)):
    plan = decide(*args)
    assert verify(*args, plan)
    print(plan.method, plan.tile(1), plan.tile(args[-1]))
PY
```

The three outputs use translated cuts, the two-offset construction and reflected crossings, in that order. The two-offset example has half-integral table entries. Their physical gap widths and all tile coordinates are integers.

- A `Certificate` is a YES result. Validate a supplied certificate with `verify(A, B, a, b, n, certificate)` before reading it.
- `False` is a proved NO. To require a rejection that also rules out fractional weight, pass `fractional=True`. This requires strict residue products for a rejection. Both modes return actual ordinary layouts for YES.
- `None` means the reader has no decision. For example the tests here leave `(141275217, 549665, 10584, 10565, 694456)` undecided.
- `plan.tile(i)` returns the lower-left corner followed by width and height at a one-based tile index. For repeated queries use `layout = plan.layout()` and `layout.tile(i)`.

All these operations take polynomial bit time and avoid generating the table or listing the tiles. Theorem 2.1 gives necessary tests. Theorems 6.1 and 9.1 and Corollary 7.3 state exact ranges. Proposition 9.2 proves least spacing for a specified schedule rule only. Proposition 10.1 places the tests in a broader arithmetic setting, where one width per residue class can still separate fractional and ordinary decisions.

## Reproduce the expanded checks

```sh
python3 -B audit_crossing_times.py
```

The [audit](audit_crossing_times.py) imports [audit_ordered_crossings.py](audit_ordered_crossings.py) for an expanded implementation on finite inputs. It compares 3,291,880 translated cells and 263,663 two-offset cells, checks 88,640 timing tests and cancels the corners of grids and gaps on 55 physical layouts. Its larger cases compare thresholds and query individual tiles without expansion. Keep Python assertions enabled. These finite checks supplement the written proofs.

