# Reading the marked-line bit stream

This extends the [typed projection proofs](marked-sweep.md) to a stream of individual bits. The declarations in this part are in `PalletLoading.Marked.Serial`. They use ordinary lists of Booleans.

## What does the reader know?

For a complete column sweep, [`readBoard`](MarkedBits.lean) takes the pallet and tile dimensions, the allowed waste $K$, the field width $d$, the choice of marked columns and one bit string. For example, the width can be the binary length of the largest dimension. The vacancy coordinates, insertion ranks, phases and orientation bits all come from the string. An unmarked column without a required restoration can use no data at all.

A sweep starts with the empty predecessor at index zero. Reading proceeds in order from the first column through the whole width. The [general sweep routine](MarkedSerial.lean) also handles a prescribed prefix of the columns or a stripe with moving endpoints. It takes the publicly visible support intervals, vacancy coordinates and marks in scan order. The two orientation histories use their own ranks. When a marked line is reached, the lengths of the restored lists determine how many orientation bits to read.

## The theorem

Suppose a real packing of $n$ tiles has $WH=nab+K$, with coprime sides $0<a\le b$ and $W,H,b<2^d$. [`real_data`](MarkedBits.lean) produces one integral packing that works for every choice of marked columns. If $M$ columns are selected and $q=\lfloor H/(ab)\rfloor$, the required number of bits is at most

$$
2Kd+4Kd+2(M+2K)(1+q)d+M\lfloor H/a\rfloor.
$$

The third term is omitted when $q=0$. The reader returns exactly the marked profiles in order, preserving arbitrary trailing bits for the next sweep. [`column_origins`](MarkedColumns.lean) gives the physical positions from these profiles. A different placement recovered by completing unobserved cells is allowed by the packing problem.

- [MarkedDigits](MarkedDigits.lean) proves exact recovery of the fixed-width integers, rank arrays and restoration records.
- [MarkedFields](MarkedFields.lean) proves that genuine fields fit, including ranks in partially restored words.
- [MarkedSerial](MarkedSerial.lean) proves decoding with the correct look-ahead schedule and orientation lengths.
- [MarkedSerialCost](MarkedSerialCost.lean) proves the exact length formula in terms of the typed records, followed by the bound.
- [MarkedBits](MarkedBits.lean) proves that grouping the listed vacancy coordinates by column gives the correct support data and establishes the full sweep theorem.

## A physical example

[MarkedBitExample](MarkedBitExample.lean) starts with the published 136 bits for the 17 by 11 board. The parser reads the vacancy, then two marked columns and one marked stripe row. Four final zero bits are required. The specific outer endpoints, marks and stripe ranges are fixed as in [the example](../marked-lines.md). The decoded profiles give twelve tiles. Together with the nineteen explicit completion tiles, the final physical test proves an optimum of 31. This statement tests the stored bit string in Lean, including rejection when the last padding bit alone is changed to one.

The full-sweep theorem is a recovery and length result. It does not prove the selection of the marks, automatic construction of all stripe windows, the uniform tiler, a general time bound, or equivalence of the Python and Lean implementations. The full-board reader deliberately visits all columns. The public Python code can stop just after the last mark. Processing the numerical board is distinct from processing only the logarithms of its dimensions.

## Replay

From the Lean directory with Lean 4.19.0 and Lake available, run

~~~sh
lake build MarkedBitExample MarkedBitReplay
python3 -B ../audit_marked_bits.py
~~~

The [Python test](../audit_marked_bits.py) calls the [Lean driver](MarkedBitReplay.lean) on whole boards and moving intervals. It compares bit streams, tile origins and unused suffixes. These finite tests supplement the proofs. The run covered 943 requests, including 377 sweeps, 377 truncations, 173 direct encodings of full boards and all 16 choices for the padding nibble of the 17-byte example.
