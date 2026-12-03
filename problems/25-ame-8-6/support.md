# A lower bound on product-basis support

If an AME(8,6) exists, it has at least **1,656 nonzero coefficients in every orthonormal product basis**. The calculation uses only the four-coordinate measurement probabilities. It gives a filter for sparse constructions.

Fix a product basis and measure in it. Multiply each word probability by 1,296. Fix outcomes on two sites. In each of the resulting 36 slices, the remaining six-coordinate words have total weight 36, and on every pair of coordinates each ordered pair of symbols has weight one. Each single symbol has weight six.

Every word lies in a unit-weight pair cell and therefore has weight at most one. Call a word heavy if it has weight one. Remove all heavy words, and let their number be $36-k$. On any pair of coordinates the heavy words occupy distinct cells. The residual distribution has exactly $k$ occupied pair cells for each pair of coordinates, all of weight one. If $k=0$, projecting the 36 heavy words onto four coordinates gives two orthogonal Latin squares of order six (index the rows by the first two coordinates and enter the third and fourth symbols). This contradicts [Stinson's theorem](https://doi.org/10.1016/0097-3165(84)90044-X).

For $k>0$, let $a_i$ count the active symbols in residual coordinate $i$. The residual weight of each symbol is integral since each occupied pair cell has weight one. A residual symbol of weight one would have only one possible partner symbol in *each* other coordinate. All its weight would sit on a single word, already removed as heavy. Hence $1\le a_i\le\lfloor k/2\rfloor$ and $a_i a_j\ge k$ for distinct coordinates.

For each heavy word let $t$ be the number of its coordinates with active symbols. Counting incidences once by coordinate and once by coordinate pair gives

$$
H=\sum t=6\sum_i a_i-6k,\qquad
D=\sum \binom{t}{2}=\sum_{i<j}(a_i a_j-k).
$$

Indeed the active symbols in a coordinate carry total weight $6a_i$ before removing heavy words, and the residual mass there is $k$. For each pair all $a_i a_j$ active-symbol cells initially have unit weight, and exactly $k$ remain occupied after removal.

With $h=36-k>0$, write $H=hq+r$, $0\le r<h$. Convexity on the integers gives $D\ge h\binom q2+rq$. For $k=1,2,3,5$ the active-size and pair-product inequalities already fail. For $k=4,6,7$ the only profiles before the convexity test are listed below (exponents denote repetitions).

| $k$ | Sorted profile | $H$ | $D$ | Required minimum $D$ |
|---|---|---:|---:|---:|
| 4 | $2^6$ | 48 | 0 | 16 |
| 6 | $2,3^5$ | 66 | 30 | 42 |
| 6 | $3^6$ | 72 | 45 | 54 |
| 7 | $3^6$ | 66 | 30 | 45 |

Thus $k\ge8$. Choose any coordinate pair in the slice. Its $36-k$ heavy cells each contribute a word and each of its $k$ residual cells requires at least two distinct words, as all residual word weights are strictly below one. Summing at least $36+k\ge44$ words over the 36 disjoint slices first gives 1,584. The [integer check](support.py) reproduces the profile exclusion. Feasibility of a size profile does not certify a state.

## A stronger bound from disjoint classes

In fact there can be at most **26 heavy words** in any slice. This gives at least **46 words per slice**. The following argument also gives a direct route to the bound independent of the numerical profile check.

Use expectation under the slice distribution divided by 36. For a heavy word $z$ let $M_z(x)$ count its matching positions with $x$. Any other supported word agrees with $z$ at most once, since each of the fifteen pair cells used by $z$ is saturated. Define
$$
J_z(x)=1-M_z(x)+6\mathbf1_{x=z}.
$$
This is the indicator of $z$ and of words missing $z$ at every position. Its expectation is $1/6$. For every coordinate $i$ and symbol $b$, pairwise uniformity gives
$$
\mathbb E[J_z\mathbf1_{x_i=b}]=\frac16-\left(\frac{\mathbf1_{z_i=b}}6+\frac5{36}\right)+\frac{6\mathbf1_{z_i=b}}{36}=\frac1{36}.
$$
Consequently $\mathbb E[J_z M_w]=1/6$ for each heavy $w$, and expanding $J_w$ yields $\mathbb E[J_z J_w]=J_z(w)/6$. Thus the events $J_z=1$ and $J_w=1$ either coincide or are disjoint on the support. Each event has weight six in the original scaling and has weight one on every individual site-symbol. Its heavy members differ at every position. There are at most six distinct events. An event with five heavy members would have a single unused symbol at each coordinate. The remaining weight one would all belong to the resulting heavy word. Thus the possible heavy counts in these events are 1 through 4, or 6.

Suppose there are at least 27 heavy words. With at most one full event (six heavy members), the maximum is $6+5\cdot4=26$. Thus there are at least two full events.

Make a $6\times6$ grid indexed by the words of the two full events. Every row word and column word agree at exactly one coordinate, as their events are disjoint. Enter the matching coordinate into their grid cell. Each coordinate occurs once in every row and column because the members of each full event use each of the six symbols there exactly once. This gives a Latin square. The grid cells correspond bijectively to coordinate-symbol pairs: each coordinate and symbol picks a unique row and a unique column.

Every supported word outside the two full events selects one grid cell for each of its coordinates. It meets every row word and column word once: each can agree at most once, and collectively the six words in either event account for six matches. The six selected cells therefore form a transversal. Words differing at all coordinates select disjoint cells.

A third full event would supply six disjoint transversals, partitioning the square and inducing an orthogonal mate by labeling each transversal with its own symbol. Exactly two events can therefore be full. If all other events have at most three heavy members, the total is at most $12+4\cdot3=24$. Thus there is a four-heavy event. Its four heavy words give disjoint transversals. There is also a residual word in the event since its total weight is six. It differs at every coordinate from all four heavy words and therefore gives a fifth disjoint transversal. The six cells left after deleting five disjoint transversals contain each row, column and symbol exactly once. This sixth transversal completes a partition, again contradicting Stinson's theorem. Thus $k\ge10$, and the support bound is $36(36+10)=1,656$.

## Probability on the largest 1,296 coefficients

In every orthonormal product basis, any 1,296 words together carry probability at most **67/72** in an AME(8,6). Equivalently, the squared fidelity with any normalized vector supported on that many words in one product basis is at most 67/72.

In fact let M be the largest individual four-site outcome probability in the chosen basis for *any* eight-site distribution. Each word has probability at most M. Two words of probability strictly greater than M/2 cannot agree on four coordinates. Fixing the first two coordinates therefore leaves a six-column array of such words in which any two rows agree in at most one column. There are at most 31 rows by Theorem 1.1 of [Sadhu, Optimal Hexary Packing Arrays, v3](https://arxiv.org/html/2608.01606v3). This step uses the cited computational classification. It gives at most 36 times 31, or 1,116, words above M/2 over all slices.

For a set of 1,296 words the mass is thus at most $(1116+180/2)M=1206M$. An AME has $M=1/1296$, giving 67/72. Projection onto the selected basis vectors and Cauchy–Schwarz give the fidelity claim. Conversely every normalized 1,296-word candidate has some four-site outcome with probability at least $1/1206$. Its marginal then has an eigenvalue at least that large regardless of the phases.

There is also an elementary bound independent of the 31-row classification. In a packing of 35 rows, each column would have five symbols occurring six times and one occurring five times. For any column pair, its one missing symbol pair must use the two deficient symbols. Appending the six deficient symbols gives a 36-row array and hence orthogonal Latin squares of order six, which are impossible. Using 34 in place of 31 gives squared fidelity at most $35/36$.

The bounded quantities concern concentration in a common orthonormal product basis. The argument does not restrict the total number of terms in decompositions using nonorthogonal product vectors.
