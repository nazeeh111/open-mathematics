# Short tiling certificates for rectangles with holes

[Read the proof](hole-ports.pdf) · [LaTeX](hole-ports.tex) · [Single-file source archive](hole-ports-arxiv.tar.gz)

**A short list of holes can describe an enormous tiling.** On each free vertical interval of height $h$, count the nonnegative integer pairs satisfying $ai+bj=h$. If each interval has at most two choices and the horizontal hole positions are fixed, the certificate uses $O((t+1)\log(t+2))$ bits for $t$ holes. It works even if the number of rows at a cut and the width and height of the board are exponential. The verifier can also reconstruct a list of $O((t+1)^3)$ rectangular grids.

## A cut through two independent regions

Use a board five units wide and nine high with $2\times3$ tiles. One hole covers the entire unit row starting at height six. The second covers the top right $2\times2$ square. In the lower region, three wide tiles meet two tall ones at $x=3$. The upper region contains one more wide tile. This is the left board in Figure 1. A single cut is both a change of orientation in one region and a hole edge in another.

Run the following from this directory, using Python 3.10 or later and the standard library.

~~~python
from hole_ports import Instance, Spec, read
from lift_hole_ports import reconstruct
from phase_strands import Layout
from record_hole_ports import encode
from waste_kernel import Grid

z = Instance(5, 9, 2, 3, 6)
holes = ((0, 6, 5, 1), (3, 7, 2, 2))
specs = tuple(Spec(w, h, x, y) for x, y, w, h in holes)
grids = (
    Grid(0, 0, 3, 2, 1, 3),
    Grid(3, 0, 2, 3, 1, 2),
    Grid(0, 7, 3, 2, 1, 1),
)
bits = encode(z, specs, Layout(grids, holes), budget=0)
assert read(z, specs, bits, budget=0).ports == 1
out = reconstruct(z, specs, bits, budget=0)
assert out is not None
print(out.grids)
~~~

## What the bits mean

Each board is normalized with coprime integer tile sides $2\le a<b$. A hole specification gives the width, height and optional left and lower coordinates. A free coordinate is written as `None`. The verifier checks each specified position. It may move a free coordinate.

* A rank in a projection is the number of contacts of that orientation below a given level. Rows with one phase can be kept in groups. Within the middle passage each group is represented just once.
* At every transfer the number of wide contacts below a continuing tile changes by a multiple of $b$. The number of tall contacts changes by the opposite multiple of $a$. Periodic weights on the two ranks therefore restore entire groups without moving a continuing tile differently on the two sides of a cut. Figure 2 illustrates the lift.
* The two openings use the exact [single-spare criterion](single-spare.md). Their ranks are recovered before the unknown shuffles are solved.
* [The reader](hole_ports.py) uses only binary arithmetic and implications. [The reconstruction](lift_hole_ports.py) keeps constant runs across adjacent spans and checks the resulting grids geometrically.

An interval with $m$ fillings contributes $\max(0,m-2)$ to the **exposure** in each column it meets. For a budget $B$ on their sum use $D=1+t+B$. The bounds become $O(D\log(D+1))$ bits and $O(D^3)$ grids. To preserve a user-supplied budget with free horizontal coordinates, use `ordered=True` in [the encoder](record_hole_ports.py). That option adds at most $\lceil\log_2\min(a,W+1)\rceil$ bits per free abscissa plus a linear number of short fields. Figure 3 shows why a horizontal order can matter. A verifier checks the actual exposure in both modes.

The default budget is zero for $H<2ab$. When $H$ has at most two fillings the default is bounded by the sum of the widths of holes of unfillable height. In these cases the default is valid for every tiling, so the extra horizontal data are unnecessary. At greater heights the general default $W\lfloor H/(ab)\rfloor$ can be exponential. Specify a smaller budget when testing a restricted problem.

For original pallet loading, `verify_pallet(A, B, a, b, n, bits)` divides by the tile-side gcd, rounds down the scaled walls and takes the smaller wall as height. It requires positive inputs and normalized $2\le a<b$. With at most two full-height fillings, unit holes for the $K$ unused cells cost $O((K+1)\log(K+2))$ bits. This leaves the unrestricted binary question open because $K$ itself can be exponential.

## Reproduce the checks

~~~sh
python3 -B audit_hole_ports.py
python3 -B audit_port_weights.py
~~~

The first audit reconstructs small tile layouts, checks the exact occupied cells and tests malformed and mutated records. The second compares physical contacts at 233,301 cuts in 3,438 weighted passages. These are finite checks of the implementation. The mathematical proof covers every size in Theorem 1.1. No Lean formalization of this theorem is claimed.

For the full-size tests in Section 8, the last unpunctured example has a 12,291-bit tile count. A 613-bit word reconstructs nine grids. The example with a full-width hole and two channels has a 12,299-bit height. A 1,135-bit word reconstructs eighteen grids. The encoder's input is an existing tiling by grids. Discovering such a tiling is outside its contract.
