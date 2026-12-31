# Why 61 bits can be enough

[Illustrated proof](forced-crossings.pdf) · [LaTeX](forced-crossings.tex) · [Source bundle](forced-crossings-arxiv.tar.gz) · [The 61 bits](diagonal-61.bits) · [Reader](run_packets.py)

How much information does a packing certificate have to add to the five inputs? On the family below, the verifier can work out exactly how long the diagonal must be. The **same word** certifies 300 tiles on the small pallet and a number of tiles with 8,198 binary digits on the large one.

## Run the example

Use Python 3.10 or newer. The demonstration uses the standard library. From this repository's root, run

~~~sh
python3 -B problems/14-pallet-loading/verify_61.py
~~~

The [program](verify_61.py) reads the certificate file. For the small pallet it checks all coordinates, both orientations, every covered cell and all four remaining unit squares. For the second it checks one envelope and reads three individual tiles.

~~~text
61 bits | 300 tiles | 4 vacant squares | 301 excluded by area
Vacant squares (27, 27) (54, 55) (81, 83) (108, 111)
Same 61 bits | 8198-bit tile count | first, middle and last tiles checked
~~~

![The full 136 by 139 pallet and a detail centered on the vacant unit square at (108, 111)](packet-example.svg)

A blue group has four columns and three rows of upright tiles. A yellow group has three columns and four rows of sideways tiles. Each group holds 12 tiles. On the left the four dots are enlarged for visibility. On the right one gap is shown at its true size relative to the adjacent tiles.

## What is in the word?

In Example 5.3 choose an integer $k\ge2$ and set

$$
  a=4k+1,\quad b=3k+1,\quad j=2k+1,\quad W=3aj+1,\quad H=4bj-1.
$$

The pallet holds $12j^2$ tiles and has $j-1$ empty unit squares. Indeed the two group dimensions are $C=3a$ and $D=4b=C+1$. The diagonal has $j$ groups, and the whole board has $j$ rows of $j$ groups. Place an upright group on the diagonal and a sideways group elsewhere. The offsets in equation (7) account for the single-unit shifts. The leftover area is smaller than one tile, so area proves optimality.

| Bits | Length | Meaning |
|---|---:|---|
| `001000` | 6 | Original order of each pair of sides, one record, two positive signs |
| `0000000000100111001000` | 22 | Horizontal ranks, order and clipped gaps |
| `0000000000100111001000` | 22 | The same data on the vertical axis |
| `11111111111` | 11 | Eleven unknowns can be recovered directly by linear equations |

The input supplies the wall lengths. Dividing the auxiliary coordinates by the respective short steps gives four quotients on each axis, in order $0,j,0,j$. The only positive gap is recorded as 2 because the header only needs to know that it exceeds one. The verifier computes the true gap $j$ from the walls. Varying $k$ changes the pallet, tile and target, with no change to the word. This illustrates the general format. The [earlier 41-bit word](replay-sweeps.md#a-41-bit-packing) is shorter on the small example alone.

From the directory containing this file, ask for a particular tile as follows. Indices start at zero.

~~~python
from verify_61 import member, word
from run_packets import read, verify

W,H,a,b,n = member(2)
reader = read(W,H,a,b,n,word())
assert reader.tile(299) == (129,130,7,9)
assert not verify(W,H,a,b,n+1,word())
assert not verify(W,H,a,b,n,word()+"0")
~~~

The check for one additional tile here concerns a particular word. The area calculation excludes all competing layouts.

## Recovering a rectangle that was never sent

The top figure in the [paper](forced-crossings.pdf#page=2) shows a different optimum for the same small pallet. Its five blue groups occupy columns 1, 4, 2, 0, 3 from bottom to top, counting from zero. Supplying just four groups forces the middle one.

~~~python
from diagonal_packets import Board, Packet
from run_packets import encode, read, select
from verify_61 import member

W,H,a,b,n = member(2)
board = Board(W,H,a,b)
full = [Packet(3*x,4*y,1,1) for y,x in enumerate((1,4,2,0,3))]
kept = select(board, full)
assert len(kept) == 4
data = encode(W,H,a,b,kept)
assert len(data) == 271
assert read(W,H,a,b,n,data).tile(299) == (127,132,9,7)
~~~

The general argument considers the rectangles between fixed obstructions. The retained entries give two lists of intervals. When the directions are opposite and the two open windows meet, the missing runs **must share a target**. If they missed, two changes in the row and column labels would have opposite signs at a common cut, giving overlap. The proof treats switches at the endpoints too. The target's ranks among the neighbors of each run recover its two coordinates.

The final verifier checks the actual reconstructed rectangles on the original pallet. It does not have to trust how they were chosen. Its loops are bounded by the supplied record count and the induced pairs of runs. A repeated packet can have exponentially many tiles inside one envelope.

## Scope of the result

After division by the tile gcd, let the reduced sides $a,b$ be at least three and coprime, and write $WH=Nab+t$. Suppose $N>0$, $0<t<\min(a,b)$, and $W,H$ differ by one from multiples of $a,b$ respectively. Let $p+1$ and $q+1$ be the positive counts of ways to write each wall as a nonnegative combination of $a$ and $b$. Set $M=(p+2)(q+2)$.

The previous [packet theorem](diagonal-packets.pdf) gave $O(M^2)$ records of $O(L)$ bits for input length $L$. The new [Theorem 1.1](forced-crossings.pdf#page=2) gives **$O(M\log(M+2))$ auxiliary bits** at the area bound. In the strict range $t\le\min(a,b)-2$ one can use $u=\min(M,m+1)$ in place of $M$, where $m$ is the [number of complete modular turns](replay-sweeps.md#which-inputs-are-covered). Deterministic search then takes $2^{O((u+1)\log(u+2))}L^{O(1)}$ bit operations. When $p,q\ge1$ this also covers all smaller requests by the [nine-grid theorem](below-area.md). For $t=\min(a,b)-1$ one tests the [aligned alternative](aligned_gaps.py) separately.

Two parts of the argument explain the improvement.

1. The [forced intersection test](forced-crossings.pdf#page=5) reconstructs up to quadratically many boxes from the retained ones. The example on page 14 concerns a particular layout. A different layout of the same pallet may be shorter.
2. The [arithmetic reader](small_rows.py) checks a proposed independent set of columns and solves for its values exactly. The existence of a short description follows from the [product bound of Aliev, Averkov, Jones and Oertel](https://arxiv.org/pdf/2606.13579v2#page=4). The digit search is an alternative way to find the arithmetic part for a fixed header.

The Python reader accepts a supplied packet word. It can also select marks from an existing list and complete a given header. The theorem's search over all headers is an existence algorithm with exponential dependence on the parameter. No such exhaustive search is needed for the demonstrations. The [shared classifier](classify.py) implements direct tests and can report UNKNOWN. The parameter can itself be exponential in $L$ and the residue hypothesis excludes many inputs. **TOPP 55 remains open in general.**

## Check the implementations

Run from this directory. The drawing check regenerates the exact SVG in memory from all 300 positions.

~~~sh
python3 -B packet_figure.py --check
python3 -B -m unittest -v test_run_packets test_extended_tests
(cd lean && lake build)
python3 -B audit_carry_lean.py
python3 -B audit_crossing_lean.py
~~~

The [Lean statements](lean/README.md#recovering-omitted-boxes) prove implications under explicit scan hypotheses. The crossing replay supplied only the visible bounding boxes for each run to Lean. It recovered 1,030 hidden targets in 32 layouts. The arithmetic replay covered 64 systems through 521 bits. The [physical union proof](lean/README.md#packets-and-their-unions) begins with physical panel records. The written argument connects the different stages and proves the certificate bound.

[All papers](PAPERS.md) · [Formal verification](lean/README.md) · [Other examples](README.md#five-squares-left-over) · [Open status and credit](prior-work.md)
