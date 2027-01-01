# A packing too large to list

[Read the illustrated paper](quasilinear.pdf) · [LaTeX](quasilinear.tex) · [Source archive](quasilinear-arxiv.tar.gz) · [Verifier](quasilinear.py) · [Replay](audit_quasilinear.py)

A pallet measuring **20,101 by 20,302** holds **40,405** tiles of size **100 by 101**. It has just two empty unit squares. The [same 327 data bits](elongated-327.hex) work when the tile count has **8,195 binary digits**. The verifier checks eleven grids in the original units in either case.

## Try it

From this directory, with Python 3.10 or newer and the standard library, run

~~~sh
python3 -B quasilinear.py 20101 20302 100 101 40405 --word elongated-327.hex
python3 -B quasilinear.py 20101 20302 100 101 40406 --word elongated-327.hex
python3 -B quasilinear.py 82 71 5 6 194 --word window-5-2.hex
python3 -B quasilinear.py 27693 65 5 6 60001
~~~

The first word is accepted. Area rules out one extra tile. The third command reconstructs 194 placements in small windows. The fourth needs only the five numbers. The verifier may reject a word even when another word proves that the tiles fit.

~~~python
from pathlib import Path
from collections import Counter
import quasilinear as q
import waste_kernel as wk

word = bytes.fromhex(Path("elongated-327.hex").read_text("ascii"))
for t in (100, 1 << 4096):
    X = wk.Instance(2*t*t + t + 1, 2*t*t + 3*t + 2, t, t+1, 4*t*t + 4*t + 5)
    counts = Counter()
    grids = q.decode(*X, word, stats=counts)
    assert counts["data bits"] == 327 and len(grids) == 11
    assert wk.check_grids(X, grids)
    assert not q.verify(*X[:4], X.n+1, word)
~~~

## What is proved

Divide the lengths by the greatest common divisor of the tile sides. Round down the scaled pallet dimensions and call the unused area after subtracting the requested tiles $K$. A negative value rules out a packing. Let $L$ denote the bit length of all five integers.

**Every feasible request** has a certificate of $O((K+1)\log(K+2))$ bits. Its verifier takes polynomial time in $L$ plus the certificate length, even on malformed words. This improves the [quadratic bound](marked-lines.md). Searching the reduced problem gives a deterministic decision in $L^{O(1)}+2^{O((K+1)\log(K+2))}$ time. Both dimensions can be exponentially large. This proves membership in NP when $K$ is bounded by a polynomial in $L$. **[TOPP 55](https://topp.openproblem.net/p55) remains open** because $K$ can also be exponential.

The arithmetic [reduction](waste-kernel.pdf) decides some cases. Otherwise it gives an equivalent small board, called the kernel. The choice of proof depends on how many pairs of counts of tile heights fill its shorter wall. If the coprime tile sides are $a<b$ and the shorter wall has length $H$, these pairs are the nonnegative solutions of $ai+bj=H$.

| Case on the kernel, after the modular test | What the verifier does | Example |
|---|---|---|
| Zero, one or two fillings | Record only the changes by vacancies and the first and last exchanges on each run of full columns. Solve for the intervening orders. | [501 by 29](elongated.md) |
| More fillings and area at least $400a(ab)^2$ | Apply the [long-strip construction](long-strips.pdf). The empty word suffices. | 60,001 tiles of size 5 by 6 |
| More fillings and smaller area | Recover line segments from two graphs. Solve one formula for all shared sides, and tile the regions opened by the vacancies. | [82 by 71](window-5-2.hex) |

[![Two drawings of the same 140 by 89 board. The left drawing retains 64 tiles on separators and five along one row. The right drawing shows all 173.](assembly-example.svg)](transport-assembly.md)

[How the window reader works](transport-assembly.md) shows the method separately on the illustrated example. The general reader chooses columns on that particular board. The [82 by 71 word](window-5-2.hex) goes through the window method in the general reader. It accounts for 106 separator tiles, three more on vacancy rows, 82 from the side orders and three from the final tiler.

## What the verifier reads

- `classify(A,B,u,v,n)` chooses a method and computes the permitted byte lengths before any numerical search. The first two integers give the pallet, the next two the tile sides. Use positive integers, in decimal or with the prefix `0b` for binary at the command line.
- `verify(A,B,u,v,n,raw)` tests one word. `decode` returns `None` on rejection, `()` for an arithmetic acceptance and a tuple of verified grids otherwise. A grid gives a lower left corner, oriented tile width and height, column count and row count. The byte records are stored as hexadecimal with up to seven zero padding bits in the last byte.
- `encode` takes a known packing of the reduced board in the axis order returned by [the kernel](waste_kernel.py). Constructing that packing can be hard. The reader can reconstruct every tile on this smaller board after a lower length check. It lifts grids and checks their footprints in the original units without iterating over their multiplicities.
- `--decide` does an exact search. The fallback can enumerate exponentially many words. Use it only for small tests. Verifying a supplied word never invokes that enumeration.

## Independent checks

~~~sh
python3 -B quasilinear.py 19 19 2 3 60 --decide
python3 -B quasilinear.py 649 13 3 4 703 --decide
python3 -B audit_quasilinear.py
python3 -B audit_strip_construction.py
~~~

The first two results are yes and no. [The audit](audit_quasilinear.py) compares 2,328 decisions to a separate first-free-cell search, checks 7,949 geometric reductions, exercises five stored-word replays and rejects malformed examples including undersized words for 16,385-bit inputs. [The direct strip test](audit_strip_construction.py) checks 156,951 grid boxes covering 4,039,408,158 tiles on 560 boards.

[The Lean reader](lean/marked-complete.md) separately proves a complete equivalence on the original five inputs with a larger bound and a finite completion search. Its search can be exponential. The quasilinear size bound and polynomial verification time are proved in the [paper](quasilinear.pdf).

[All papers](PAPERS.md) · [Verification scope](verification.md) · [Prior work](prior-work.md)
