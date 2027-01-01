# Lean verification of the least-waste representative

An input packs if its original pallet contains the requested number of rectangles at real coordinates, with each rotation chosen independently. The theorem [`real_minimum`](lean/LeastLift.lean) uses this predicate on the five integers. It sorts the two tile labels, divides by their gcd and rounds both pallet lengths down. A profile records **all** nonnegative pairs of short and long lengths that fit one wall.

The representative has positive coprime tile lengths and exactly the same two profiles. It works for every requested count. A negative result from any of the five signed tests rules out a packing. When the tests pass, no board with those profiles has less waste, including after its own gcd normalization. Passing the tests alone does not settle feasibility.

## How to read the proof

| Module | Mathematical step |
|---|---|
| [LeastProfiles](lean/LeastProfiles.lean) | The support of a wall is the maximum new length of a fitting pair. Tightening a representative to both supports preserves the two profiles. The proof uses `AxisChange.equivalent` for real placements. |
| [LeastParents](lean/LeastParents.lean) | A maximizing pair at the center can be chosen to maximize the left parent as well. A possibly different pair works for the right parent. This proves support linearity on both cones. |
| [LeastCone](lean/LeastCone.lean) | Each rejected mediant puts all admissible directions on the same side. Following the source terminates and produces adjacent parents whose sum is admissible. Every admissible integer direction is a positive integer multiple of that sum plus a nonnegative multiple of one parent. |
| [LeastWaste](lean/LeastWaste.lean) | Two independent changes of axis on the same packing cancel the unknown orientation counts. The mixed bounds and support linearity give the quadratic identity, the minimum and the criterion for a constant ray. |
| [LeastInflate](lean/LeastInflate.lean) and [LeastThin](lean/LeastThin.lean) | For any positive integer factor, both walls times this factor are shorter than the new tile area. Each wall has a unique filling in counts. One scale is dyadic. The other matches `Reduction.unique` and has explicit output bounds. |
| [LeastGrids](lean/LeastGrids.lean) and [LeastLift](lean/LeastLift.lean) | Applying the support once to each coordinate of a grid origin preserves separation and containment, with the same orientation and row and column counts. A valid layout on the new board therefore gives a layout on the original board and a real packing. |
| [LeastTransfer](lean/LeastTransfer.lean) | The recursive chain reader is sound on any representative and complete for finite trees on positive primitive boards. The marked reader on the center is sound and complete with at most $28230\max(1,K)^3$ bits, where $K$ is the center waste on a feasible request. |
| [LeastWheel](lean/LeastWheel.lean) | With $k=h-1$, four rectangular grids certify every member of the square family. For $m\ge2$ its waste drops from $(m-1)^2$ to one. For $k>0$ the marked certificate for the original request has at most 28230 bits. |

The construction in Lean uses a finite search over pairs and a single mediant at a time. The machine proofs establish the mathematical statements. They do not certify the running time of the accelerated Python search, the floor-hull algorithm or the byte parser. The marked reader can spend exponential time on finite completion. Its bound is polynomial in a numerical waste parameter, which can itself be exponentially large in input bits. The tree result assumes no bound on the size of a shortest tree.

## Reproduction

Use the project's Lean 4.19.0 toolchain. From the pallet-loading directory run

```sh
(cd lean && lake build LeastWheel LeastReplay)
python3 -B audit_least_lean.py
```

The [cross-check](audit_least_lean.py) supplies the same inputs to Lean and Python. It compares all three output boards, all five signed coefficients, the rejection test, the unique-filling construction and support values including directions with a zero coordinate. The four-corner tests also expand the small number of tiles in each lifted witness and check every pair of rectangles on the original pallet. Verification of the theorem for arbitrary cardinalities is independent of these finite tests.
