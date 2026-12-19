# Replaying the heterogeneous codes in 500 and 680 coordinates

[Ravi Tandon, Theorem 2](https://arxiv.org/abs/2608.30273) and
[L. Tang](https://github.com/gomyway/c9-shannon-c7-lower-bound-certificate/tree/b5d6c2c2c981f89f5c62f3db9d26dab045464f81)
give earlier seven-cycle lower bounds. The [input hashes](tang.json)
pin three JSON files from [Tandon's repository](https://github.com/tandonravi/C7-Shannon-Capacity-Heterogeneous-Recursion/tree/c753408492dde92a239708986d16c15dbf6c3235)
and Tang's certificate. Run the [independent replay](tang.py) from the
problem directory with Python 3.11 or later.

```sh
python3 -IB audit/tang.py .work/heterogeneous --fetch
```

The first run uses Git for the pinned data. Omit `--fetch` to repeat
offline. The replay runs no code from either download. It uses the
project's five-letter geometry and [BPZ product tables](../data/rules.json).
[Full integers](../data/earlier-powers.json) are base ten.

| Construction | Length | Digits in size | Root rounded down at 30 places |
|---|---:|---:|---:|
| Tandon | 500 | 257 | 3.258832620353266309121539051810 |
| Tang | 680 | 349 | 3.258838705444608832377288434426 |

Writing $M$ for the first size and $K$ for the second, the checks give
$K^{500}>M^{680}$, $t^{500}>M$ and $t^{680}>K$ with
$t=3.258852124626$. Every root enclosure is tested by integer powers.

## Separation and counting

In the order $B,N,A,D,O,H,V$ we use the seven BPZ sets, with
$N,A,D$ the parts of the auxiliary code having respectively no contact,
vertical contact and horizontal contact. Each set is a code. An edge
between labels means every cross pair separates. The five-letter bit
sets give all edges in `EDGES`. Swapping $A,D$ together with $H,V$
permutes this graph. For each output union the program checks every
pair of distinct product rows for an edge in a common position. For
each required output edge it checks every cross pair in the same way.
Within a single product two different choices differ in some factor,
where the code property applies. This proves the induction for the
ordinary, ternary and terminal tables. In particular the size of a
union is the sum of the products of the constituent sizes.

A heterogeneous step keeps the four main outputs $B,O,H,V$ of an
ordinary step. Another left gadget with the same four main sets
supplies the three auxiliary sets $n,a,d$. In the implementation a
main product is identified by its actual operands, with a separate
operation for the simultaneous swap. The equality test uses identity
of the operands at a product. This enforces equality of the sets even
when two gadgets of the same size could have different words.

Split each of two side codes into $u,v$ and $w,z$ according as its
words avoid the **ordinary** left $N$ or touch it. Then $uN,wN$ are
edges, as are $uv,wz$ because each split partitions a code. The other
extra edges come from the auxiliary gadget and its shared main sets.
The three replacement unions are

$$
 nN\cup uD\cup wA,\qquad aN\cup vD,\qquad dN\cup zA .
$$

The check of `SCH` uses precisely this extension of the edge list.
There is no need to separate the two side codes from one another.
The operands of the next ordinary and heterogeneous products are the
same when their main sets must agree.

## Side counts

The ten-letter side code starts with 134,753 words after applying
$(a,b,c,d,e)\mapsto(2-b,d,a,2-c,e)$ modulo seven to each five-letter
part. This map preserves confusability. Each of the eight new words
has just its own removed word as neighbour in the old code, and
distinct new words separate. Each exchange removes a contact with
$2N$ (the ten-letter neutral class) and adds a word with no such
contact. The final count of words without contact is 27,488.

For larger steps each target neutral or auxiliary part is a union of
rectangles. For a source word the program sets one bit per target
rectangle met in a factor. Intersecting the masks of all factors
tests contact with the full rectangles exactly, since the coordinates
are disjoint. For longer ordinary products the neutral part is even
parity in the choices between $N$ and $A\cup D$, by the binary rule.
Thus a two-bit mask records the possible parities of contacts.
Concatenation takes all exclusive-or sums of a parity from each mask.
A mask that lacks even parity counts towards the side size sought.

For a second evaluation of the product rule let $h_0,h_1,h_2,h_3$
count masks with no parity, even only, odd only and both. The four
statistics

$$
 \sum h_i,\qquad h_1+h_2+h_3,\qquad h_1+h_2,\qquad h_1-h_2
$$

multiply individually on products and add over separated unions.
For the last two statistics a product is pure exactly when each
factor is pure, with signs multiplying. These statistics recover
$h_0+h_2$. The replay checks agreement at every transformed side.
The last such calculation for Tang has total
121947917749163375722991 and count 44503522527412807055847.

Finally the ternary product uses widths in five-letter units, followed
by the four-fold terminal table. The two lengths are
$20(6+11+8)=500$ and $20(7+15+12)=680$. The calculation matches the
pinned decimal claims and verifies all pairs by the preceding induction,
including words represented only through the product rules.

## A second code in 680 coordinates

[André Röhrig's seven-instruction refinement](https://github.com/AndreRoehrig/optimization-constants-certificates/blob/812a0aa62e5ca32d6c3d09efa98045dca0bc6489/notes/c9.md)
uses the same terminal rule, now with arguments of widths $8,15,11$.
Rerun with the additional [JSON data](https://github.com/AndreRoehrig/optimization-constants-certificates/blob/812a0aa62e5ca32d6c3d09efa98045dca0bc6489/certificates/c9.json)
using the command below.

```sh
python3 -IB audit/tang.py .work/heterogeneous --roehrig --fetch
```

The checker verifies the identities of all seven instructions, including
the reused $g_1$ and the two label reversals. Each additional level of
nesting uses the same shared-main-set test and measures the transformed
side against the ordinary neutral class at the new level. For instance
the last side for $g_5$ has 121942473833101309174511 words, with
44431175826547604084615 avoiding the neutral set. The two mask
evaluations agree. Separation follows at all depths from the preceding
product and replacement checks. After the 680-coordinate terminal
product, the 349-digit size agrees exactly with the pinned claim. It
exceeds Tang's size and its 680th root rounds down to
$3.258839160955833304357738395172$ at 30 places. The strict upper
comparison against $t^{680}$ is checked with integers.
