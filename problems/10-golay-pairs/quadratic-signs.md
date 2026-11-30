# A quadratic sign test from the autocorrelations modulo eight

For the two signed, disjoint supports $U=S\setminus T$ and $V=S\cap T$ in the [selector reduction](odd-fold.md), let $x_i$ be one bit at every occupied position. Sign $-1$ corresponds to bit one. At positive lag $k$ the edge set $E_k$ consists of the pairs $(i,i+k)$ both in $U$ or both in $V$. Write $e_k=|E_k|$, and let $C_k$ count edges whose endpoint bits differ. The signed correlation at this lag is $e_k-2C_k$. Thus every lag must have even $e_k$ and must satisfy $C_k=e_k/2$.

The low bit of this equation gives an affine equation over $\mathbb F_2$ in the original sign bits. Solve these equations simultaneously, expressing all possible signs as $x=x_0+\sum_j y_jg_j$. No sign symmetries need to be fixed. For the next bit use
$$
 \operatorname{bit}_1(C_k)=\binom{C_k}{2}\bmod 2
   =\sum_{e<f\in E_k}\ell_e(y)\ell_f(y),\qquad
 \ell_{(i,j)}(y)=x_i+x_j.
$$
Indeed, the sum counts pairs of negative edges, and $\binom{c}{2}$ is odd precisely for $c=2,3\pmod4$. Each $\ell_e$ is affine. Equating this second bit to that of $e_k/2$ therefore gives a polynomial of degree at most two. Its unique multilinear coefficients are obtained from evaluations at the zero vector, the individual unit vectors, and their pairwise sums. This uses $y_j^2=y_j$ for bits. The two bit constraints together require the correlation to vanish modulo eight.

Eliminate these polynomials as rows over $\mathbb F_2$ with columns for the constant, the variables, and their square-free pairwise products. A row equal to the constant one excludes all signs. When Gaussian elimination leaves a consistent system, all linear rows obtained by cancelling the quadratic terms remain necessary. Parametrize their solutions and test the original integer lag sums on the remaining assignments. If the dimension exceeds the requested enumeration limit the program reports **unknown**. It prints a sign mask whenever all integer lag sums vanish.

| Length | First bit rejects | Second bit rejects | Left for direct signs | Assignments per remaining pair |
| ---: | ---: | ---: | ---: | ---: |
| 106 | 94 | 6 | 2 | 8 |
| 122 | 128 | 4 | 2 | 8 |
| 130 | 78 | 14 | 0 | 0 |

At length 106 all eight assignments for either remaining pair have sparse correlation $-40$ at lag four. At 122 the corresponding value is $-48$. This independently checks the sign exclusions in the exhaustive finite results. The polynomial test also recovers signs for all four parity survivors in the length-10 control. It makes no claim about lengths omitted from the search.

Run from this directory:

~~~sh
python3 signs_mod8.py 106 < certificates/106-selectors.tsv
python3 signs_mod8.py 122 < certificates/122-selectors.tsv
python3 signs_mod8.py 130 < certificates/130-selectors.tsv
python3 folded_lift.py 5 | python3 signs_mod8.py 10
~~~
