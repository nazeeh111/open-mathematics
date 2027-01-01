# Two ways to fill the height

[Verification program](elongated.py) · [327-bit example](elongated-327.hex) · [452-bit example](elongated-452.hex) · [Physical replay](replay_elongated.py) · [Tests](audit_elongated.py)

A 501 by 29 pallet holds 726 rectangles of size 4 by 5. The remaining area is nine unit squares. Along a full column, the only possible height sums are

$$
29=6\cdot4+1\cdot5=1\cdot4+5\cdot5.
$$

Setting aside one tile of each orientation leaves a block of height 20. This is the extra period. A transfer replaces five contacts of height four by four contacts of height five, or the reverse. The certificate lets a verifier reconstruct the 480 columns between the first and last transfers from the two ends.

## Run the five-input verifier

Use Python 3.10 or newer from this directory. The five arguments are the original pallet sides, tile sides and requested number of tiles, written in decimal or in binary with a `0b` prefix.

~~~sh
python3 -B elongated.py 501 29 4 5 726 --word elongated-452.hex
python3 -B elongated.py 501 29 4 5 727 --word elongated-452.hex
python3 -B elongated.py 20101 20302 100 101 40405 --word elongated-327.hex
~~~

The 452-bit record accepts 726 tiles in six grids. The area bound rules out 727. The final example gives 40,405 tiles in eleven grids. A rejected proposal by itself does not rule out all packings. This reader includes the arithmetic decisions of the [waste reduction](waste-kernel.pdf) and its geometric branch for a height with at most two fillings.

The second word also applies to two exponentially long walls with **coprime tile sides**. For $t=2^{4096}$ the two walls each take 8,194 bits and the count takes 8,195 bits. The reader computes eleven grids and checks their bounding boxes.

~~~python
from pathlib import Path
import elongated
import waste_kernel as wk

t = 1 << 4096
X = wk.Instance(2*t*t+t+1, 2*t*t+3*t+2, t, t+1, 4*t*t+4*t+5)
data = bytes.fromhex(Path("elongated-327.hex").read_text("ascii"))
out = elongated.decode(*X, data)
assert out and len(out) == 11 and wk.check_grids(X, out)
~~~

## When does this apply?

After dividing all lengths by the greatest common divisor of the tile lengths and rounding the wall lengths down, let $K$ be the area remaining after the requested tiles. The [kernel](waste_kernel.py) first decides some cases arithmetically. Otherwise it gives an equivalent smaller board with the same $K>0$. Put the longer kernel wall first, with sides $W\ge H$, tile lengths $2\le a<b$ and $P=ab$.

The column reader supports any reduced height with zero, one or two nonnegative solutions of $ia+jb=H$. The two examples above have two solutions. In this case

$$
H=P+ua+vb, \qquad 0\le u<b,\quad 0\le v<a.
$$

The two filling counts are $(u+b,v)$ and $(u,v+a)$. With just one filling the flag for a transfer is always zero. With no filling every column has a vacancy. In all three cases **at most $40(K+1)\lceil\log_2(W+1)\rceil$ data bits** suffice. At most seven zero bits pad the last byte. Since $W$ is polynomial in $K+1$ on the reduced board, this is $O((K+1)\log(K+2))$ bits. The value of $K$ can still be exponential in the original input length.

Long boards arise at arbitrarily large scales. For $b\ge3$ put $a=b-1$, $P=ab$, $H=P+a+b$, $W=b^2P+1$ and $n=b^2H+1$. The [six-grid family](replay_elongated.py) attains the area bound with $K=a+b$. Both $W/P$ and the ratio $WH/(K P^2)$ grow without bound.

## What is in the word?

1. The vacant unit cells appear in lexicographic order. Give the initial counts of contacts for the two orientations. All first-column tiles start at zero.
2. At a cut beside a vacancy, separate the two ordered lists by tile orientation. In each list erase the contacts that renew at the cut. The remaining contacts must be identical on both sides. They divide the erased letters into runs, including empty runs. Send the indices and new sizes of only those runs whose counts change.
3. Send the two counts below each vacancy. For each continuing tile the difference in opposite-type predecessor counts must be a specified integer to keep the same height. The verifier expresses this equality by implications between comparisons.
4. For a maximal stretch of at least two full columns, send a flag for the presence of transfers. If there are any, give the first and last transfer cuts, the two counts below each opening, and the outgoing excess orientation. The two ordinary ends preserve their projected lists.
5. The [two-opening tests](criterion.py) give the remaining conditions as clauses involving at most two comparisons each. Solve all clauses together. Construct the middle from the two orders by [comparable movements](comparable_rows.py) or [opposed movements](opposed_rows.py). The physical replay checks every kernel column and continuing rectangle before lifting the packing.

## Interface

- `encode(A,B,u,v,n,grids)` takes the packing of `waste_kernel.reduce_pallet(...).core` in its native axis order. Use an empty list on arithmetic acceptance.
- `decode(A,B,u,v,n,raw)` takes a bytes object. It returns original-coordinate grids, an empty tuple on arithmetic acceptance, or `None` for rejection or an unsupported branch. The Boolean interface is `verify`.
- `encode_core` and `decode_core` work directly on the supported small board with its longer wall first. The explicit tile records are tuples of lower left corner, width and height. `limits_core` returns the minimum and maximum data bit counts for this branch.
- Both readers guard the length before numerical expansion of the kernel. They may reconstruct every tile on that reduced board. The original number of tiles is never used as an iteration limit.

## Audit

~~~sh
python3 -B replay_elongated.py
python3 -B audit_elongated.py
~~~

[The replay](replay_elongated.py) regenerates the two example words. It also checks a width reduction with a 4,100-bit tile count. [The audit](audit_elongated.py) independently enumerates all 1,755 packings on five small requests, then checks their encodings. In 362 cases decoding changes the tiling while keeping every vacant cell.

A separate set includes 605 generated packings with 45,697 physical tiles. It exercises 506 comparable pairs of openings, eight opposed pairs and 129 single transfers. For 55 middle intervals a [separate check](reference_ports.py) fixes the boundary intrusions and uses the [connected-complement tiler](uniform-stairs.md) to find a completion. Finally, the audit tests every bit flip of both public byte strings, 80 other strings and 98 truncations. Every accepted alternative is checked as an actual packing.
