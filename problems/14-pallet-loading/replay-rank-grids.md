# Grid certificates for pallet packings with fixed column counts

[Paper](rank-grids.pdf) · [Source](rank-grids.tex) · [arXiv bundle](rank-grids-arxiv.tar.gz)

**694,456 tiles fit.** The 52 bands in Figure 1 use 17 instructions to describe 312 grids. Their total area leaves 10,545 units uncovered. The earlier [time tests](crossing-times.pdf) and [ordered block rule](residue-schedule.pdf) left this input undecided.

## Read the first and last tile

Run with Python 3.10 or later from this directory.

```sh
python3 -B - <<'PY'
import rank_grids as rg

args = (141275217, 549665, 10584, 10565, 694456)
certificate = rg.decide(*args)
assert rg.verify(*args, certificate)
assert sum(len(p.grids) for p in certificate.panels) == 312
assert certificate.tile(1) == (0, 0, 10584, 10565)
assert certificate.tile(694456) == (141264633, 539100, 10584, 10565)
print(next(rg.bounds(*args))[1])
PY
```

The [reader](rank_grids.py) accepts pallet width and height, tile sides and requested count in that order. It uses [crossing_times.py](crossing_times.py), [reflected_crossings.py](reflected_crossings.py) and [thin.py](thin.py).

- `decide` implements Theorem 2.2 for the ratio 15 to 37. A certificate gives a packing. `False` proves impossibility. Passing `fractional=True` restricts negative answers to those also excluding fractional weight. `None` is inconclusive.
- `verify` checks any supplied list of panels against the five original inputs. Every panel contains solid grids in its own coordinates. The panel height and its vertical repeat count specify the offset of the next panel. The whole arrangement can be transposed.
- `certificate.tile(i)` gives the lower left corner and two side lengths of tile number `i` in the original units. Verify a certificate before querying it.
- `bounds` yields the recognized parameter records and conditional bounds of Theorem 2.1. These bounds apply to feasible layouts and do not decide whether such a layout exists. The repeated-panel existence bound in Theorem 4.1 has no computed general constant. The fixed-parameter integer programs in Theorem 6.1 are proved in the paper.

## Recheck the proofs on layouts

```sh
python3 -B audit_rank_grids.py
```

The [audit](audit_rank_grids.py) checks all 65,536 binary start patterns in a 4 by 4 square and reconstructs a 4,100-bit count from six signed corners. It rebuilds the 312 symbolic runs from complete lines of marks and compares all 48,516 pairs. It checks 80 positive and 40 negative five-field inputs and rejects malformed records. It also reads all 104,683 tiles in 25 small independent layouts constructed by the earlier reader. It tests the projection on 22 of them and reconstructs the complementary orientation on all 25, checking the latter tile for tile. A panel moves between different pallets with as many as 2^1024 copies. All finite replays supplement the paper proofs. Keep Python assertions enabled.

## Where the general result applies

The paper assumes equations (1)–(5) for a particular width and a height with unique orientation counts. Put L equal to the smaller count on a full column and q equal to the ceiling of the ratio T/R defined there. When the waste is smaller than both normalized tile sides and q and L grow polynomially in the input length, every feasible instance has a certificate using at most 3(qL)² solid grids. At any waste in this family another bound is 4 + 14Lu, where u is the width residue modulo b. Fixed q and L give a polynomial-time decision procedure in this regime. Neither conclusion covers arbitrary pallet loading.

