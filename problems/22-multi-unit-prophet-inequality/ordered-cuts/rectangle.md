# A local recursion on the selection–rejection rectangle

Put $m=n-k>0$. A distribution on words is entirely represented for this game by the $km$ probabilities
$$x_{a,b}=\Pr(\text{the }a\text{th selection precedes the }b\text{th rejection}),\quad 1\le a\le k,\quad 1\le b\le m.$$
They decrease weakly in $a$ and increase weakly in $b$. Conversely **any** such matrix in $[0,1]$ is feasible. Draw one $U$ uniformly on $[0,1]$. Set the number of rejections before selection $a$ equal to the first $b-1$ with $U\le x_{a,b}$, or $m$ if the row has no such $b$. These numbers are nondecreasing in $a$ and specify a word. Its probabilities are exactly the matrix entries.

Fix any such matrix. Set $D_{a,0}=D_{0,b}=0$. The smallest excess of a cut over $kq$, for a comparator prefix reaching $(a,b)$, is given by
$$D_{a,b}(q)=\min\{D_{a-1,b}(q)+(1-q)x_{a,b},\ D_{a,b-1}(q)+q(1-x_{a,b})\}.$$
For a comparator arriving via selection, the random word's corresponding selection is strictly earlier precisely when it precedes rejection $b$. For arrival via rejection, the random word's rejection is strictly earlier precisely when it precedes selection $a$. The two events are complements in each cell. The initial costs are zero because placing a selection or a rejection as early as possible precludes strictly earlier occurrence of that rank. Consequently the exact fixed-horizon value is the maximum over these monotone matrices of
$$\inf_{0<q\le1}\frac{kq+D_{k,m}(q)}{B_n(q)}.$$

**Layer optimum.** At a fixed $q$ independent Bernoulli decisions until a boundary give
$$x^*_{a,b}(q)=\Pr(\operatorname{Bin}(a+b-1,q)\ge a).$$
Indeed this is the probability of reaching the $a$th success before the $b$th failure. Such decisions give every prefix comparator the same cost at that layer: the Bernoulli process can be stopped at the smaller rectangle's boundaries, preserving all comparisons involving its first $a$ selections and $b$ rejections. Hence the two terms in the recursion agree for $x^*$. At every vertex the common value is
$$G_{a,b}(q)=B_{a+b,a}(q)-aq=\mathbb E\min\{\operatorname{Bin}(b,q),\operatorname{Bin}(a,1-q)\},$$
where the two binomials in the minimum are independent. Here $B_{t,j}$ denotes the expected capped count with cap $j$. The last identity separates any $a$ reference positions from the $b$ other positions: among the latter's successes the prophet can gain at most the number of failures in the reference set.

**Exact regret representation.** Along any comparator path the costs for $x^*(q)$ telescope to $G_{k,m}(q)$. For a general matrix $x$ the difference from the comparator cost at $x^*$ is a sum of local errors. At an interior arrival vertex $(a,b)$, the error (ideal cost minus actual cost) is
$$(\mathbf1_{\{\text{selection step}\}}-q)\bigl(x^*_{a,b}(q)-x_{a,b}\bigr).$$
Initial boundary steps have zero error. The least possible normalized worst-case regret $1-\mathrm{val}(k,n)$ is therefore the minimum over monotone $x$ of the maximum over paths and supremum over $q>0$ of this sum divided by $B_n(q)$. The update uses only the two neighboring vertex values. A uniform adjacent comparison still requires controlling the normalized path errors when one rejection column is added.
