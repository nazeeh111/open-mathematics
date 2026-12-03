# A uniform total-descent bound for every fixed remainder

Fix any tournament on $r\ge1$ vertices, adjoin $u\to v$, and orient the other $2r$ incident edges independently and uniformly. Whatever the fixed tournament, the probability that reversing $u\to v$ strictly decreases the total number of simple directed cycles is between
$$\frac12-\frac{1}{2\cdot4^r}\binom{2r}{r}\quad\text{and}\quad\frac12.$$
More generally, the probability that the signed change lies in any specified set of $s$ integers is at most the sum of the $s$ largest binomial coefficients of order $2r$, divided by $4^r$ (use all levels if $s>2r+1$). This applies in particular to a small interval around zero.

**Proof.** Let $K_{xy}$ count all simple paths from $x$ to $y$ in the fixed remainder, including the singleton at $x=y$. Write $p_x=1$ if $u$ beats $x$, and $q_x=1$ if $v$ beats $x$. The change is
$$D=p^t K(1-q)-q^t K(1-p).$$
Indeed, rooting each changed cycle just after its distinguished edge specifies exactly one interior path. The two terms give the gained and lost cycles respectively. Interchanging $p,q$ negates $D$.

Order the attachments by inclusion in the Boolean cube of the $2r$ coordinates $(p,1-q)$. Turning on any one coordinate increases $D$ by at least one. For a $p_x$ coordinate the increment is $(K(1-q))_x+(K^tq)_x$, and its two diagonal contributions sum to one. For a $(1-q)_x$ coordinate the increment is $(K^tp)_x+(K(1-p))_x$, with the same diagonal contribution. All remaining terms are nonnegative.

Along any maximal chain, $D$ therefore takes any given value at most once. A uniformly random ordering of the coordinates yields a maximal chain that visits any specified point on level $j$ with probability $1/\binom{2r}{j}$. Let $f_j$ denote the fraction of level $j$ in the specified event. Its expected number of visits is $\sum_j f_j\le s$. Since each $f_j\le1$, the total cardinality $\sum_j f_j\binom{2r}{j}$ is at most the sum of the $s$ largest coefficients. Apply this for $D=0$ and use sign symmetry to get the probability of strict descent.

For the cyclic three-vertex remainder, $K$ is the all-ones matrix, so $D=3(|p|-|q|)$, where the bars count ones. All middle-level points give ties. Thus the lower bound is attained in this example. The proof uses neither independence among paths nor any symmetry of the fixed remainder. It controls a random attachment at one designated edge. A particular tournament can still belong to the nondecreasing half for that edge. The existence of a decreasing edge in every nontransitive tournament remains open.

[Ordered-interior identity](endpoint-weights.md) · [Separate lengthwise bound under residual symmetry](endpoint-orbits.md)
