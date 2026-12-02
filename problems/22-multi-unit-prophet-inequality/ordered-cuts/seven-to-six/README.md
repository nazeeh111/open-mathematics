# Failure of uniform rejection deletion from seven draws to six

At capacity two, the [five-to-four result](../five-to-four/README.md) shows that deleting a uniformly chosen rejection from each decision word improves every distribution's ordered-cut guarantee. At seven draws the same projection can reduce the guarantee.

Let $D$ delete one of the five zeros uniformly from each length-seven word, and let $R_n(\pi)$ be the minimum normalized cut value for a word distribution $\pi$, as in the [ordered-cut characterization](../README.md). Use the following seven-draw distribution, specifying each word by its two zero-based selection times.

| Selection times | Mass in millionths |
| --- | ---: |
| $(0,1)$ | 7809 |
| $(0,6)$ | 216368 |
| $(1,2)$ | 33691 |
| $(1,3)$ | 71599 |
| $(1,4)$ | 65567 |
| $(1,6)$ | 51549 |
| $(2,5)$ | 187603 |
| $(3,4)$ | 50293 |
| $(3,5)$ | 122638 |
| $(4,6)$ | 192883 |

For each seven-draw comparator $p$, write $a=\mathbb E_\pi H(W,p)$ and $b=2-a+\mathbb E_\pi J(W,p)$. The trial cut slack is
$$
a+bq-\frac{867}{1000}B_7(q).
$$
In the degree-seven Bernstein basis its coefficients are $a+bj/7-(867/1000)\min(j,2)$ for $j=0,\ldots,7$. A nonnegative coefficient list establishes nonnegativity on its whole interval. Otherwise, the verifier subdivides at the midpoint by averaging adjacent coefficients in the de Casteljau triangle, then tests both resulting lists. Exact rational subdivision closes all 21 comparators with 89 intervals in total. This proves $R_7(\pi)\ge867/1000$ for the continuum of layers.

For $D\pi$, the six-draw comparator with selection times $(3,5)$ and layer $q=53/100$ gives the exact normalized cut
$$
\frac{412885226500}{476377464279}<\frac{867}{1000}.
$$
The verifier computes this by enumerating the five deleted positions in each support word and evaluating the projected cuts directly. The certificate excludes uniform rejection deletion as a guarantee-preserving map for every word distribution. The original adjacent-horizon comparison concerns maxima over the two word simplices and remains separate.

Run `python3 verify.py` from this directory to check both inequalities using the Python standard library.
