# A period-eight agreement pattern at length eight times an odd integer

**Theorem.** Let $n=8k$ with $k$ odd. If the agreement selector of a binary aperiodic Golay pair repeats a block of length eight, then there is a binary aperiodic Golay pair of length $n/2$. The conclusion also holds when the selector with period eight compares one row with the reversal of the other.

In particular, a least length outside the generated family cannot have this property. At length 136 it would imply a pair at 68, excluded by the [classification through 100](https://www.norbertwiener.umd.edu/crowds/documents/borwein_ferguson.pdf).

## Four residue sets are impossible

Normalize the selector to contain zero. Each residue block selects one member from each reflected pair $i,7-i$. Denote the four chosen residues by $R$. The signed rows $P,Q$ on the common support $S=R+8[0,k-1]$ are complementary as in [the selector reduction](paper.pdf). Sum each row in each residue: the two sums at $i\in R$ form a vector $v_i$ with both coordinates odd, since $k$ is odd. For any $j\not\equiv0\pmod8$, the sum of $v_i\cdot v_{i+j}$ over the occupied residue pairs vanishes. It groups all original lag sums congruent to $j$ modulo eight, including the corresponding negative lags. Such a cyclic equation is preserved under any affine permutation of the residues with odd multiplier.

Consider $R=\{0,4,5,6\}$. Put $h_i=0$ if the two coordinates of $v_i$ agree modulo four and $h_i=1$ if they are negatives. For any pair, its dot product is two modulo four exactly when the two labels agree; otherwise it is zero modulo four. The lag-three equation has the single edge $5,0$, forcing $h_5\ne h_0$. Lag four has twice the dot product of $v_4,v_0$, so this dot product vanishes as an integer and $h_4\ne h_0$. At lag two the edges are $4,6$ and $6,0$; their sum can vanish modulo four only when $h_4=h_0$, a contradiction. The same exclusion applies to $R=\{0,1,2,4\},\{0,1,3,5\},\{0,2,3,6\}$ via $i\mapsto i+4,3i+1,5i+2$ modulo eight, respectively.

## Four residue sets compress

For the remaining four normalized sets, map $8q+r$ to $4q+b(r)$ as follows. In each row the listed values of $b$ correspond to the ordered list of residues.

| $R$ | $b(r)$ |
| --- | --- |
| $0,1,2,3$ | $0,1,2,3$ |
| $0,1,4,5$ | $0,1,2,3$ |
| $0,2,4,6$ | $0,1,2,3$ |
| $0,3,5,6$ | $0,1,3,2$ |

These maps preserve equality of differences. For each displacement $d$ from zero through seven the output displacement $b(s)-b(r)+4\lfloor(r+d)/8\rfloor$ is the same for every $r,s\in R$ with $s=(r+d)\bmod8$. This is a finite check on the displayed table. Adding eight to a displacement adds four to its image. The image displacement is allowed to be negative. By bijectivity it cannot be zero at a nonzero realized lag.

Both signed rows now fill the complete interval of width $4k$. A combined correlation at a positive compressed lag is the sum of the original combined correlations over the positive input lags that map to either orientation of this lag. Reversing an edge preserves the product of its real signs. Hence every such sum vanishes, as required.

[period_eight.py](period_eight.py) checks all eight masks, the cyclic relabellings and every realized residue difference.
