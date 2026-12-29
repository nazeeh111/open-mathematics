# Why 1,039 A10 sheets cannot fit on A0

Noel Friedrich proved that exactly **1,038** rectangles of size $37\times26$ fit on a board of size $1189\times841$ with edges parallel to the walls. His [construction](https://github.com/noel-friedrich/paper-packing/blob/409da61bcb9ca1e5a601e90e242a7bf637c44995/lower-bound/forp_1038s-1189x841-37x26.txt) gives the lower bound. His [FUN 2026 paper, *1038 A10s Fit into One A0*](https://doi.org/10.4230/LIPIcs.FUN.2026.18) gives a computer-assisted upper bound using cell weights. Here is an arithmetic proof of that upper bound. It also corrects an auxiliary statement in Section 3 of the paper.

## The upper bound in four numbers

Multiply every length and every lower-left coordinate by $19/26$, then round down. This changes the dimensions as follows.

| | Original | Rounded |
|---|---:|---:|
| Board | $1189\times841$ | $868\times614$ |
| Sheet | $37\times26$ | $27\times19$ |

Why does the packing survive? Consider any one of the separating inequalities, say $x+w\le x'$ for an item with left edge $x$ and width $w$ and another item with left edge $x'$. With $s=19/26$ we have

$$
\lfloor sx\rfloor+\lfloor sw\rfloor
\le \lfloor s(x+w)\rfloor
\le \lfloor sx'\rfloor.
$$

This also works for vertical separations and for the walls. It permits real starting positions and independent quarter turns. Every original packing therefore gives a packing of the same count after rounding. But

$$
868\cdot614=532\,952<533\,007=1\,039\cdot27\cdot19.
$$

Thus 1,039 sheets are impossible. The same argument works for any positive scale that leaves both tile lengths positive after rounding.

## Which instance is smallest?

Two instances are equivalent here if on each axis they admit exactly the same pairs $(i,j)$ of nonnegative integers recording how many long and short sides can fit in that length. See [Martins and Dell, *The minimum size instance of a Pallet Loading Problem equivalence class*](https://doi.org/10.1016/j.ejor.2006.03.009) and [Lu and Cha, *A fast algorithm for identifying minimum size instances of the equivalence classes of the Pallet Loading Problem*](https://www.sciencedirect.com/science/article/abs/pii/S0377221714001234). The use of a one-way implication for an upper bound is classical too. [Letchford and Amaral, *Analysis of upper bounds for the Pallet Loading Problem*, Sections 2.3–2.4](https://doi.org/10.1016/S0377-2217(00)00163-6) discuss equivalence and relaxation separately.

[Section 3 of Friedrich’s paper](https://drops.dagstuhl.de/storage/00lipics/lipics-vol366-fun2026/html/LIPIcs.FUN.2026.18/LIPIcs.FUN.2026.18.html) identifies the original dimensions as already minimal because both walls admit perfect sums. Those sums preclude shortening the walls while holding the sheet dimensions fixed. Allowing the sheet dimensions to change gives a smaller equivalent instance.

Indeed multiply the rounded dimensions by $37/27$ and round down. This recovers precisely

$$
\left(\left\lfloor\frac{37\cdot868}{27}\right\rfloor,
\left\lfloor\frac{37\cdot614}{27}\right\rfloor,
\left\lfloor\frac{37\cdot27}{27}\right\rfloor,
\left\lfloor\frac{37\cdot19}{27}\right\rfloor\right)
=(1189,841,37,26).
$$

Each scaling preserves all fitting sums in the forward direction by the same floor inequality. The two directions together prove equivalence. No assertion that coordinates return to their initial values is needed.

The smaller instance is **minimal in all four dimensions**. Let $u,v$ be the long and short sides of a sheet in any equivalent integral instance. Along the original wall of length 1,189 the following tests hold.

| Fits | Length | Does not fit | Length |
|---|---:|---|---:|
| $4\cdot37+40\cdot26$ | 1,188 | $16\cdot37+23\cdot26$ | 1,190 |
| $23\cdot37+13\cdot26$ | 1,189 | $2\cdot37+43\cdot26$ | 1,192 |

Each admitted sum must remain smaller than the excluded sum beside it. Hence $12u>17v$ and $7u<10v$. The positive integers $x=12u-17v$ and $y=10v-7u$ satisfy

$$
u=10x+17y\ge27,\qquad v=7x+12y\ge19.
$$

The first wall must accommodate $23u+13v\ge868$. The second wall must accommodate $15u+11v\ge614$, since $15\cdot37+11\cdot26=841$. This proves minimality. The correction leaves Friedrich's optimum and his weight certificate intact.

## The other paper sizes

For the 66 pairs in [Friedrich’s A-series table](https://github.com/noel-friedrich/paper-packing/tree/409da61bcb9ca1e5a601e90e242a7bf637c44995/Am_in_An), the ordinary area bound already matches the supplied layouts in 59 cases. The other seven use just three scales. Each row gives the upper bound by dividing the rounded board area by the rounded tile area and taking the integer part.

| Small sheet on large sheet | Ordinary area bound | Scale | Rounded board | Rounded sheet | Optimum |
|---|---:|---:|---:|---:|---:|
| A8 on A0 | 259 | $5/37$ | $160\times113$ | $10\times7$ | 258 |
| A9 on A0 | 519 | $5/37$ | $160\times113$ | $7\times5$ | 516 |
| A10 on A0 | 1,039 | $19/26$ | $868\times614$ | $27\times19$ | 1,038 |
| A9 on A1 | 259 | $5/37$ | $113\times80$ | $7\times5$ | 258 |
| A10 on A1 | 519 | $10/37$ | $227\times160$ | $10\times7$ | 518 |
| A9 on A2 | 129 | $5/37$ | $80\times56$ | $7\times5$ | 128 |
| A10 on A2 | 259 | $10/37$ | $160\times113$ | $10\times7$ | 258 |

For A10 on A1, the implication used for the upper bound is strict. The length $10+31\cdot7=227$ fits the new wall, although $37+31\cdot26=843$ exceeds the original 841. This illustrates why an upper bound can use a relaxation.

The [independent checker](check_friedrich.py) reads the original arrangements, checks every pair of sheets and compares the count with the bound. It also verifies the four large integer weight certificates at the same revision. All 66 checks passed. These numerical results belong to Friedrich and the cited sources. The proof here applies existing ideas to particular dimensions. It gives no general certificate for the five-input problem.
