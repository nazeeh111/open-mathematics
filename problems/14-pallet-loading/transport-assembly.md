# From four gaps to 173 tiles

[Check the word](transport_assembly.py) · [Certificate](assembly-140.hex) · [Illustration source](assembly_figure.py) · [Replays](replay_assembly.py) · [Independent checks](audit_assembly.py)

The pallet is 140 by 89 and every tile is 8 by 9. The area allows at most 173 tiles. They fit with four unit squares still empty. More than one tiling has those gaps. Here a reader starts with a word from one packing and recovers another, changing 26 placements.

[![Thirteen separators meet 64 tiles and three short pieces of row 80 locate five more. The verifier recovers 94 tiles using the side orders and finds the last ten by tiling the remaining cells. Four dark dots are enlarged for visibility.](assembly-example.svg)](assembly-example.svg)

## Try the five original inputs

From this directory, use Python 3.10 or newer and the standard library.

~~~sh
python3 -B transport_assembly.py 140 89 8 9 173 --word assembly-140.hex
python3 -B transport_assembly.py 140 89 8 9 174 --word assembly-140.hex
python3 -B assembly_figure.py --check
~~~

The first command accepts. The second request is impossible by area. In general, rejection of a proposed certificate only rules out that word. The arguments may also be written in binary with a `0b` prefix.

The [file](assembly-140.hex) has 8,360 data bits, stored in hexadecimal. This is a reproducible test of a general bound. A direct list of 173 positions could be shorter on this example.

## How the reader fills the board

1. **Locate the gaps.** Coordinates start at zero at the lower left. The vacant cells lie in row 80 at columns 80, 97, 114 and 131.
2. **Read the separators.** Columns 20, 58 and 96 go all the way up. In each of the four resulting strips, mark rows 19 and 57. Add short columns at 77 and 115 above row 57. The thirteen segments encounter 64 tiles. The reader handles the four gaps with four [transport queries](transport_queries.py), using the results to reconstruct projected lists of tiles on the separators.
3. **Choose the orders together.** Each list gives the order within one orientation. A Boolean comparison says which of two unlike tiles comes first. A tile that meets two neighboring windows must be the same on both sides of the separator. The [four-sided solver](cell_solver.py) produces constraints on the shared comparisons. The example uses 47 Boolean variables and 88 clauses. Eleven windows without vacancies contribute 94 interior tiles.
4. **Finish the three windows with vacancies.** In those windows, three short pieces of row 80 locate five more tiles. Removing all the known tiles and gaps leaves regions with connected complement. The [uniform tiler](stair_reader.py) supplies the last ten tiles.
5. **Check the geometry.** The program checks all the smaller board's tile positions and lifts the result to the original dimensions. On a geometric acceptance it returns rectangular grids. Their bounding rectangles and counts can be checked without listing their individual copies.

## Which bit bound applies?

This page describes the **standalone** reader. The [general verifier](quasilinear.md) uses a different choice of method. It chooses columns on this illustrated 140 by 89 pallet. Use the 82 by 71 example in the general guide to test the window method there.

The [allowed-waste reduction](waste_kernel.py) first divides by the greatest common divisor of the tile sides and rounds down the scaled walls. The normalized area left by the requested count is $K$. A negative value rules out a packing. The reduction decides some instances and otherwise preserves $K$ while reducing the dimensions. In the table $W\ge H$ and $a<b$ refer to this reduced instance, $P=ab$, $q=\lfloor H/P\rfloor$, and $C=10^{10}$ is the constant in the reduction.

| Branch | Condition | Evidence |
|---|---|---|
| Arithmetic | The reduction decides the problem | Empty word on acceptance |
| [Vertical cuts](phase-strands.md) | $H<P$ | $O((K+1)\log(K+2))$ bits with no transfers |
| Assembly | $H\ge P$, $q\le3Ca$, $WH\le30 C^2 K P^2$ | $O((K+1)\log(K+2))$ bits |
| [Marked lines](marked-lines.md) | Remaining geometric inputs | $O((K+1)^2)$ bits |

For these reduced boards $b\le6K$. Every surviving board with $H\ge CP$ lies in the assembly range because the reduction leaves $WH<5a(CP)^2$. When the short tile length is at most four, the assembly branch simply observes the columns with vacancies and specifies the ranks of long contacts. It uses the same transport reader.

The verifier takes time polynomial in the combined lengths of the input and word. It can expand the reduced board in the assembly branch after checking the word length. The original pallet can have exponentially many tiles. Even the shorter bound can be exponential in the binary input length because $K$ itself can be that large. [TOPP 55](https://topp.openproblem.net/p55) remains open.

## Python interface

~~~python
from pathlib import Path
import transport_assembly as ta
from waste_kernel import Instance, check_grids

X = Instance(140, 89, 8, 9, 173)
raw = bytes.fromhex(Path("assembly-140.hex").read_text("ascii"))
assert ta.branch(*X) == "assembly"
result = ta.decode(*X, raw)
assert result and check_grids(X, result)
~~~

- `branch(A, B, u, v, n)` returns `"arithmetic"`, `"strands"`, `"assembly"` or `"marked lines"`. All five fields must be positive integers.
- `encode(A, B, u, v, n, grids)` takes a packing of `waste_kernel.reduce_pallet(...).core` in its native axis order. Each grid gives the lower left corner, width, height, column count and row count. Supply an empty list for an arithmetic acceptance. Constructing a word assumes a given packing. The short-strand encoder may search for arithmetic data.
- `decode(A, B, u, v, n, raw)` takes a Python bytes object. A rejected word returns `None`. Arithmetic acceptance returns `()`. Geometric acceptance returns verified grids in **original coordinates**. `verify` returns only the Boolean answer for this word.
- `encode_core` and `decode_core` run the assembly branch directly on supported kernels with the longer wall first. They take or return individual physical tile records with four integer fields. `limits_core` gives the lower and upper numbers of data bits used in the length checks.

### What the assembly word contains

The five integers determine the parsing branch. Assembly fields use the most significant bit first. The reader first requires at least two coordinate fields per vacancy. Each field has the bit length of $W$. The vacancy list is strictly increasing in lexicographic order. For each modulus $a,b$ a length field and a [graph description](transport_codec.py) follow. The length field uses the bit length of that graph's numerical bit cap.

The remaining fields give ranks and residues of deleted runs, ranks and type bits for junction tiles, sublist boundaries and ranks of long contacts where a whole order is needed. The reader knows the field counts from the geometry and decoded projections. Only the last byte can contain zero padding, with fewer than eight unused bits. For the illustrated example the two graphs together use 7,686 of the 8,360 bits.

## Replay and stress tests

~~~sh
python3 -B replay_assembly.py
python3 -B audit_assembly.py
~~~

The [replay](replay_assembly.py) compares the encoded and decoded statistics, regenerates the 173-tile certificate and tests the lifts directly. It also reverses the axes, scales by $2^{4096}+7$ and leaves residual strips at the right and top.

| Original pallet | Tile | Count | Data bits |
|---|---|---|---|
| $17\times11$ | $2\times3$ | 31 | 2,778 |
| $20{,}101\times20{,}302$ | $100\times101$ | 40,405 | 6,631 |
| $140\times89$ | $8\times9$ | 173 | 8,360 |

The middle word also works for $t=2^{4096}$ with coprime tile lengths $t,t+1$, wall lengths $2t^2+t+1,2t^2+3t+2$ and count $4t^2+4t+5$. The two normalized walls each take 8,194 bits. The count takes 8,195 bits. Both instances reduce to a 56 by 67 board with 125 tiles of size 5 by 6, and the same word gives 25 grids on each original board.

The [audit](audit_assembly.py) checks 1,890 spacing choices, short and long input guards, a lift across a 4,096-bit period count, five adjacent wall vacancies with a separator ending in a vacancy, and 22 closed walks measured two ways in both transport groups. It also tests 95 single-bit mutations. These finite tests supplement the proofs.

[Paper index](PAPERS.md) · [Verification scope](verification.md) · [Earlier work](prior-work.md)
