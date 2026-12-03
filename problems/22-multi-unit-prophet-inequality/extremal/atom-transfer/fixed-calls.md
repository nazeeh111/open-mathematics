# Optimizing the entire extension with the shorter calls held fixed

The [single-atom move](README.md) is part of a finite optimization involving just $k$ extra real variables, irrespective of the horizon. This gives the best upper bound obtainable from *all* compact laws that preserve the shorter optimizer's call values on its decision thresholds. The restriction fixes its online value at the shorter horizon. Its shorter prophet reward may change.

Use the notation $n,N=n+1,G,M$ and $\theta_j$ of the [adjacent transfer](README.md). Let $0=b_0<\cdots<b_d=M$ be the distinct short reachable thresholds including zero. The original compact call is affine between these nodes and constant after $M$, since its body support is these nodes. Consider any replacement compact pair with call $H$ such that $H(b_i)=G(b_i)$ for every $i$. In particular the mean remains one. Such a call is nonnegative, convex and nonincreasing with Lipschitz constant at most one. Thus $H\le G$ on each finite interval by the chord inequality, and after $M$ by monotonicity.

Let $D_N$ denote the original long online value. For a vector $u=(u_1,\ldots,u_k)$, set $u_0=0$. Form the list of pairs
$$
 (b_i,G(b_i))\quad(0\le i\le d),\qquad
 (\theta_j+u_{j-1},\ G(\theta_j)-u_j)\quad(1\le j\le k).
$$
Use the following finite test for feasibility. Require $0\le u_j\le G(\theta_j)$, equal ordinates at equal abscissae, and, after sorting and merging ties, consecutive secant slopes in $[-1,0]$ that are nondecreasing. Write the resulting distinct pairs as $(w_l,h_l)$ in increasing order, with last index $L$, and set $s_l=(h_{l-1}-h_l)/(w_l-w_{l-1})$ for $1\le l\le L$. Define
$$
 E_N(u)=N h_L+\sum_{l=1}^L(w_l-w_{l-1})B_{N,k}(s_l).
$$
Then the minimum longer ratio among all replacements is exactly
$$
 \min_{u\ \mathrm{feasible}}\frac{D_N-u_k}{E_N(u)}.
$$
In particular, finding one feasible vector whose quotient is at most $\operatorname{val}(k,n)$ suffices to certify the desired adjacent comparison.

**Necessity.** All short reachable state values are unchanged by Bellman induction on the call constraints. In the long problem, once a rejection has occurred every continuation is one of those states up to relabeling the number of past rejections. Only the $k$ states reached by accepting every previous draw require new values. Define $u_j$ as the fall in the value with $j$ slots left on this path. By induction from $u_0=0$, the reject successor stays fixed and the accept successor loses $u_{j-1}$. Therefore the threshold becomes $\theta_j+u_{j-1}$ and $u_j=G(\theta_j)-H(\theta_j+u_{j-1})$. Nonnegativity follows from $H\le G$ and monotonicity. At the root the decrease is $u_k$. The secant conditions now follow from the shape of $H$.

**Sufficiency and attainment.** Interpolate the listed pairs linearly and extend constantly to the right. The secant constraints make this the call of a compact pair: its survival is $s_l$ on each open interval and zero above $w_L$, and its escaped mean is $h_L$. Backward induction using the prescribed ordinates gives the claimed online decrease at each state. The same interpolation maximizes the prophet among all calls meeting these data. On each interval the average survival is fixed at $s_l$, so concavity of $B_{N,k}$ gives the stated upper bound by Jensen; beyond the last node $B_{N,k}(q)\le Nq$ bounds the body and escaped contributions by $Nh_L$. The interpolant attains both bounds. This is the [call-node prophet envelope](../compaction/README.md) applied at the moving long nodes.

The feasible set is compact. Each $u_j$ lies in $[0,1]$. Along a converging sequence of feasible vectors the associated interpolants are uniformly bounded and 1-Lipschitz. On a fixed closed interval containing all abscissae, a uniformly convergent subsequence preserves the ordinate constraints, convexity and monotonicity, including at colliding nodes. Conversely the secant test reconstructs an interpolant at the limit. The envelope is continuous there: fix the ordering of the finite list along a subsequence; each collapsing interval contributes at most $k$ times its vanishing width, and all remaining terms converge. The denominator is at least $k$ by comparing to taking the first $k$ draws and including the escaped mean. This proves attainment. Piecewise sorting and the binomial polynomials also give a finite semialgebraic decision test when the old data are algebraic.

For $k=1$ the only new node is $M+c$, so the feasible interval is exactly $0\le u_1\le cm$ where $m=\Pr(Y=M)$. The interpolant moves probability $u_1/c$ from $M$ to $M+c$ and reduces the escaped mean by $u_1$. Thus for one selection the highest-atom family already gives the complete optimum subject to the short call constraints.

For multiple slots, changes inside old gaps can improve on a tail move. The [exact two-slot calculation](two-slot.py) uses three short draws and a mean-one compact fixture with successive body survivals $3/4,1/2$ on intervals ending at $2/3,1$, with escaped mean $1/3$. The fixture serves to test the reduction; its short optimality is unnecessary. All three constructions give short online reward $5/2$. Moving mass $1/5$ to $4/3$ reduces the longer ratio from $80/87$ to $346000/379473$. Holding that move fixed and inserting the second long node at $9/10$ reduces it further to $236944400/260230389$. Run `python3 two-slot.py` to replay the reward and ratio comparisons using exact fractions.

## A strict distinction at the actual short optimizer

For two slots and three short draws the [exact short optimizer](../../one-rejection/transfer/README.md) has survival $p,q$ on $(0,a),(a,1)$ with $a=q/(1-p+q)$ and escaped mean $c=1-a$. The root threshold at four draws is $\theta=(2-p)a$, obtained by subtracting $D_{3,1}=1+2c$ from $D_{3,2}=3-pa$. Write $B(e)=4e-4e^3+2e^4$ and $L(e)=4e-B(e)$. The four-draw online and prophet rewards are
$$
 D=3-pa+c+q(1-\theta),\qquad P=4c+aB(p)+cB(q).
$$
The exact enclosures give $a<\theta\le\theta+cq<1$. Thus any highest-atom move of height $0<h\le c$ and mass $0\le e\le q$ lowers the online value by $qhe$. For a fixed moved mean $u=he$ the prophet loss $hL(u/h)$ is minimized at $h=c$, by convexity and $L(0)=0$. Over this entire family the ratio is therefore at least the minimum of $(D-cqe)/(P-cL(e))$.

Every such ratio exceeds $0.913$. In the trial slack at $0.913$, replace the convex function $L$ by its affine tangent at $0.226$ and check positivity of this lower bound at both endpoints $0,q$. In the fixed-call family instead take $h=c,e=0.217$, set $x=\theta+ce$, and lower the call at $x$ by $0.013$. This changes the survival in the two pieces of $(a,1)$ to $q+0.013/(x-a)$ and $q-0.013/(1-x)$. The slopes obey the secant conditions, and the four-draw ratio is below $0.9111$. This separates the two extension families by more than $0.0019$ at the true short optimizer. It gives an upper bound on the unrestricted four-draw value. Run `python3 optimal-two-slot.py` for the integer interval replay.
