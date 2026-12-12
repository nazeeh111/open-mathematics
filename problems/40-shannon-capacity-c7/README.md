# Shannon capacity of the seven-cycle

**Verified lower bound.** There is a code of size [M](data/verified.json) in 700 coordinates with

```math
3.258840754810526494145134986341
< M^{1/700} < 3.258840754810526494145134986342.
```

The lower endpoint improves the [cycle 23 witness](data/comparison.json) of Casey-allard by more than $6.44\cdot10^{-11}$ in rate. Both powers have dimension 700. The two exact counts satisfy $M^{700}>K^{700}$. The second decimal bounds this particular code. The all-powers ceiling is still [Lovász's](https://doi.org/10.1109/TIT.1979.1055985) $7\cos(\pi/7)/(1+\cos(\pi/7))$. The capacity remains open.

[Attribution and file terms](NOTICE.md) · [Exact replay history](data/replays.json) · [Construction data](data/code.json.gz) · [Search](search/)

## A limitation of projection bounds

[Paper](trace-bound/main.pdf) · [LaTeX](trace-bound/main.tex) · [Source archive](trace-bound/arxiv.tar.gz)

For every real $p>0$ and every integer $d\ge1$, the Schatten projection bound satisfies
$\mathcal O_p(C_7^{\boxtimes d})=(7/2)^d$. This also covers the extension to $0<p<1$ for classical capacity. Consequently even grouping letters and changing the exponent cannot beat Lovász's bound on this graph. The [projection formulation](https://arxiv.org/abs/2612.15316) is due to Yinan Li, who credits Erald Cala with an independent trace-norm bound. The proof in the paper is uniform in matrix dimension. It gives $n/2$ for every cycle of length $n\ge6$ and every $p>0$.

## Translation-invariant inertia bounds

[Paper](inertia/main.pdf) · [LaTeX](inertia/main.tex) · [Source archive](inertia/arxiv.tar.gz) · [Two exact checks](inertia/)

For Hermitian weighted adjacency matrices whose entries depend only on the difference vector, let $I_d$ be the optimum inertia bound on $\alpha(C_7^{\boxtimes d})$. Then $I_d^{1/d}\to 5$. No permutation symmetry is assumed. The proof uses Ramsey's theorem and a finite set of exact integration rules. The two checkers verify these rules in different bases and cover all 5,040 orderings. This is a limitation of the method. With arbitrary weights an elementary clique cover already gives a limsup at most $7/2$.

## Tensor powers on constant-composition codes

[Paper](tensor/main.pdf) · [LaTeX](tensor/main.tex) · [Source archive](tensor/arxiv.tar.gz)

Consider tensors whose powers restrict to nonsingular diagonals on every code in which all words have the same symbol counts. The paper gives a finite test for this property. It proves that geometric rank is at least the Haemers minrank over the algebraic closure. The result extends [Mergen's clique-fitting bound](https://www.gokhanmergen.com/agentic-information-theory/papers/haemers-quantum-functional-barrier.html) to this larger class. On the seven-cycle the optimal exponential rate is $7/2$ when one optimizes on each strong power or its largest composition class separately. For powers of a single admissible matrix on largest classes the optimum is $7/2^{6/7}$. Both values concern limits of the method.

## Rank rigidity in the third and fourth powers

[Paper](rigidity/main.pdf) · [LaTeX](rigidity/main.tex) · [Source archive](rigidity/arxiv.tar.gz) · [Cover checker](rigidity/cover.py)

Every rank-49 fitting matrix in dimension three determines an affine cover by binary cubes. Compatibility of its two-dimensional sections forces a new lower bound on minrank in dimension four. Over every field the fourth minrank lies between 175 and 189. Run `python3 -IB rigidity/cover.py` to check the upper endpoint. The exact fourth minrank in [Mergen’s second question](https://www.gokhanmergen.com/agentic-information-theory/papers/haemers-quantum-functional-barrier.pdf#page=15) remains open. This result limits a method of proof and leaves the Lovász ceiling unchanged.

## Verify without search

Run these commands in this directory using Python 3.11 or later. The certificate and its inputs are included.

```sh
python3 -B verify.py
python3 -B check.py
python3 -B encode.py 0 1
mkdir -p .work
cc -O3 -std=c11 audit/allpairs.c -o .work/allpairs
python3 -IB audit/cubes.py .work/allpairs
```

[The first checker](verify.py) proves separation by cyclic bit shifts and intersects row masks. [The second](audit/cubes.py) uses the fact that two words are confusable precisely when their translates of the binary cube intersect. It scans every pair of rows in C and computes the counts by a different parity formula. The [random-access encoder](encode.py) accepts any integer from zero through $M-1$. The samples in [the controls](check.py) exercise the encoder. The exhaustive arguments below establish separation for the entire code.

## How to read the certificate

Points in a factor are little-endian integers in base seven with five digits. Two symbols separate when their difference modulo seven lies in $\{2,3,4,5\}$. A row lists factors whose Cartesian product is taken in the given order. Within a product, different words differ in some independent factor. Between products, the checker exhibits a slot in which every pair of points separates. This rules out overlap and justifies addition of the product sizes.

The seven seed families are derived in `seed()`. In an ordinary binary product, label N describes an even number of seed letters A or D, with all remaining letters N. The union of A and D describes odd parity. This follows at each step from the five even and four odd terms in S2a. Reversing the two ports preserves these two classes.

**Coordinates matter.** In side books of widths three through nine each stored point $(a,b,c,d,e)$ emits $(a,2-c,e,b,2-d)$ modulo seven. This is an isometry, so the checker may test separation before the map. It must count parity after the map. Width two instead uses $(2-b,d,a,2-c,e)$ on each seed point before applying Inan's exchanges. The resulting 134,753 pairs are emitted directly.

For each emitted point record which of N and the union of A and D its closed neighborhood meets. Across a row combine possible parities by XOR. An outside word has no possible even parity. Thus it is separated from every ordinary N of the same width. Each book splits into an outside part of size $Q$ and its complement of size $J-Q$. They separate because the book is independent.

The [layout](data/rectangles.json.gz) selects the products, with [rules](data/rules.json) for ordinary operations. For a heterogeneous node with auxiliary source $x$, right operand $r$ and horizontal and vertical books $h,v$, replace the three ordinary rows of families by

```math
\begin{aligned}
N&=x_N r_N\sqcup h_{\rm out}r_D\sqcup v_{\rm out}r_A,\\
A&=x_A r_N\sqcup h_{\rm in}r_D,\\
D&=x_D r_N\sqcup v_{\rm in}r_A .
\end{aligned}
```

Juxtaposition denotes an ordered Cartesian product. An own book uses the left operand's A and D as outside and N as inside. The remaining families keep their ordinary expansions. The checkers recursively verify every required separation in each union through the children, with base cases at the seed sets, the two parts of the same book, and an outside part against a pure even family. No general correctness assumption about an optimizer is needed.

The seven variable books have 22, 61, 186, 586, 1,981, 5,856 and 21,278 rows. There are 632 distinct factors, 5,407,027 within-factor point pairs and 245,661,304 side-row pairs. All 22,001 terminal products use widths $(40,80,55,40,80,55,175,40,80,55)$. The check covers 242,011,000 terminal pairs. The population of the disjoint union is $M$. Its existence implies the displayed capacity lower bound by the definition of the supremum.

## Replay prior work

The [input digests](sources.json) pin the 20 data files. The [fetcher](fetch.py) needs Git and network access only to populate missing inputs. No downloaded code is executed.

```sh
python3 -B fetch.py .work/donors
python3 -B replay.py .work/donors .work/replayed
python3 -IB audit/cubes.py .work/allpairs .work/replayed/c23.json.gz
```

[The decoder](replay.py) rebuilds LVfa, Sparks's first witness, LaVerdi, Feng, Sparks X002, Ahmed, and Casey-allard cycles 4, 5, 19, 20, 21, 22 and 23. These are independent mathematical replays. Sparks's Dec 7 [original](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/tree/1445683bc145445cfd1bcb7753782479565e2a9e/updates/2026-12-07) and [successor](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/tree/708730d9ba17032513c8e515c315d2201c7fe967/updates/2026-12-07) have identical witness SHA-256 `e50245bf8d594265c91cc90c134feca20cec0a47618e0d6f308c0d1d8c73fcf1`. Later evidence concerns formal verification. For each pair of rates the comparisons use integer cross powers. No individual improvement in a side book is counted as a capacity record.
