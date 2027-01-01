# Selecting the marked columns from the bits

[MarkedAutomatic](MarkedAutomatic.lean) supplies an automatic version of [the marked-column reader](marked-bits.md). The first fields specify all vacant coordinates. Mark a column exactly when it contains one of those cells. The reader thus needs neither a list of columns nor an external mask.

## A complete record for the short branch

[MarkedKernel](MarkedKernel.lean), in namespace `PalletLoading.Marked.Serial`, starts with the five positive integers and the existing [Lean waste kernel](KernelRaw.lean). If the kernel returns a search board, write $W,H,a,b$ for its sides and $K$ for its positive waste. The arithmetic in this Lean kernel uses its own thresholds. It can return different boards from the Python kernel.

The theorem `short_kernel` applies when $H<3ab$ and the original real packing exists. It gives a bit string of length at most **$618K^2$**. From this string and the search board the decoder recovers the vacant cells and all marked profiles, including the correct origins of the tiles on those columns. It consumes the whole word. The proof begins by rounding and sorting a packing. It makes no assumption about the original symmetry or order.

Here is the count. The integer field width $d$ is $21+4(\lfloor\log_2 K\rfloor+1)$, hence at most $25K$. There are at most $K$ marked columns, at most $4K$ ranks, and $2K$ vacancy coordinates. Because $q=\lfloor H/(ab)\rfloor\le2$, the two restoration streams together require at most $18K$ further fields. The orientation bits cost at most $K\lfloor H/a\rfloor\le 3Kb$. With $b\le6K$ the total satisfies

$$
24Kd + 3Kb \le 600K^2+18K^2=618K^2.
$$

The decoder checks the word length before creating the numerical board data. The theorem `size_guard` bounds the width, height and tile count by the earlier polynomial in the actual supplied length when this test passes.

## What remains to tile?

Reserve every tile that intersects a marked column. Removing these tiles and the vacancies leaves a region with connected complement.

- `to_boundary` gives a path using at most one turn for each removed cell. Travel horizontally in its tile to a marked column, then down the column. At a vacancy no horizontal travel is needed.
- `residual` proves that the unreserved tiles cover exactly the remaining cells.

Thus the recorded partial layout has a genuine completion. It is enough to compute any completion. The theorem `verified` proves that the final grid check implies a packing in the **original real problem**, even if the proposal function is untrusted. The short-height restriction applies to the length and existence theorem. Soundness of the post-check has no such restriction.

These proofs establish the record, its recovery and the geometry of completion. They do not implement or assume the correctness of the polynomial [uniform tiling algorithm](../uniform-stairs.md). The Lean verifier is parameterized by a proposal function and does not by itself prove a running-time bound for finding the remaining tiles. A numerical bound in $K$ can still be exponential in the binary input length.

## Reproduction

From the Lean directory, run

~~~sh
lake build MarkedKernel MarkedAutoReplay
python3 -B ../audit_marked_auto.py
~~~

The [Python test](../audit_marked_auto.py) first reads the kernel boards returned by Lean. It constructs a separate stream from the geometry, supplies the explicitly checked result of [the tiler](../stair_reader.py), and compares the two encodings and all decoded origins with the [Lean driver](MarkedAutoReplay.lean). Each instance also tests surplus bits, empty data, a missing tile, and repeated tiles. The explicit completion supplied to the test driver is separate from the marked-line word.

The test reads 179 kernel outcomes. Four produce different dimensions from the available Python layouts and are excluded explicitly. The remaining 175 agree on all 156,498 transmitted bits, including 66 transpositions and five cases with inputs exceeding 512 bits. The replay reserves 415 tiles and reconstructs 1,185. Twenty completions differ from their supplied sources. All 875 checks pass.
