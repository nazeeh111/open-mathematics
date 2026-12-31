# Why one corner bounds a whole rectangle

The policy in [the paper](comparison.pdf) labels each decision with
a number between zero and one. The mean label at an interior visit is
its probability of taking the offer. All the **largest** labels are
reserved for the end of the game, when there is no choice left.
We charge only decisions where there really is a choice.

Two facts make this saving useful. First, weighting a beta density
by a power of the odds gives another beta density. Second, at a fixed
upper fraction of labels, the share of a moment carried by that fraction
**decreases** when either budget increases. Consequently, one can
certify how much to subtract over a rectangle using its upper corner.

## The share of a moment

Let $K$ be the number of selections and $M$ the number of passes.
For $Q$ with law $\operatorname{Beta}(K,M+1)$ put

$$
 R=\frac M K\frac{Q}{1-Q},\qquad
 X=\frac{R^d}{\mathbb E R^d},\qquad 0<d<M+1.
$$

The normalized variable $X$ has mean one. Its *upper share* at
$u\in[0,1]$ is the contribution to its mean from the largest $u$
fraction of observations. For instance, the upper share at $0.1$
is the fraction of the total coming from the largest tenth.

**Claim.** If $K\le K'$ and $M\le M'$, the upper share at each
$u$ is at least as large at $(K,M)$ as at $(K',M')$. This holds
even for positive real parameters.

**Proof by independent multiplication.** Draw independent gamma
variables $G,H$ of shapes $K',M'+1$ at rate one. Independently draw
$B,C$ with beta laws of parameters $(K,K'-K)$ and $(M+1,M'-M)$,
respectively, also independently of each other. For a zero parameter
difference take the factor to be one. The products $BG,CH$ are
independent gamma variables of shapes $K,M+1$. Indeed a beta fraction
of a gamma total has this law by the change of variables from two
independent gammas to their sum and their fraction.

The odds therefore have the laws $G/H$ at the larger budgets and
$(G/H)(B/C)$ at the smaller ones. Taking the power and normalizing
shows that

$$
 X=X'\,Z,\qquad Z=(B/C)^d/\mathbb E(B/C)^d,
$$

where $X'$ has the larger budgets and $Z$ is independent of it.
The restrictions on $d$ ensure finite denominators. Select the
largest $u$ fraction using $X'$ alone. Its expected contribution to
$X$ is exactly its contribution to $X'$ because $\mathbb E Z=1$.
Choosing by $X$ itself can only increase the first contribution.
For $u=0$ both contributions vanish and for $u=1$ both equal one.
For $0<u<1$, if $A$ is the upper event with threshold $t$ for $X$ and $B_0$
is any event of the same probability, then
$(X-t)(1_A-1_{B_0})\ge0$ pointwise. This proves the claim.

This argument also proves the convex order comparison by conditional
Jensen. The same multiplicative coupling works for any two independent
gamma ratios with both shape parameters increasing. The proof of this
real-parameter formulation is mathematical. The Lean proof below
takes a different route for the integer case needed in the application.

## The exact subtraction

Let $r$ be the longer guarantee, $C=K(1-r)$ and $p_*$ the cutoff
between interior and forced labels. By Proposition 2.1 of the paper,
weighting each visit label $P$ by $1-P$ gives the measure
$Mr\,\mathcal L(Q)$. Its mass on the forced part is exactly $C$.
In particular

$$
 u=\Pr(Q>p_*)=\frac C{Mr}.
$$

For an integer $1\le d\le M$, suppose the charge at a free
decision with take probability $p$ is

$$
 \frac{1-p}{M}\left(\frac{M p}{K(1-p)}\right)^d.
$$

The function $(1-p)(p/(1-p))^d$ is convex on $[0,1)$. It is the
perspective of $x\mapsto x^d$. By conditional Jensen and the pooled
measure, the sum of charges, weighted by visit probabilities, is at most

$$
 r\,\mathbb E[R^d\,1_{Q\le p_*}]
 = r\prod_{i=0}^{d-1}\frac{1+i/K}{1-i/M}\,
   \Pr\{\operatorname{Beta}(K+d,M+1-d)\le p_*\}.
$$

The equality follows by multiplying the density and cancelling the
beta normalizations. The excluded probability is exactly the upper
share of $X$. The [Lean proof](anc/Comparison/Truncated.lean)
uses the continuous extension $(1-P)\operatorname{odds}(\min(P,p_*))^d$
before subtracting the forced part. No unbounded test function
is passed to the label identity.

Suppose now that throughout a rectangle we know $C>C_0>0$ and
$r\le r_0$. At its upper corner $(K',M')$ choose any $0<q<1$ with

$$
 M'r_0\Pr\{\operatorname{Beta}(K',M'+1)>q\}\le C_0 .
$$

That corner tail has probability at most $u$ for every pair in the
rectangle. By the claim and monotonicity in $u$, it is safe throughout
the rectangle to subtract the fraction

$$
 \Pr\{\operatorname{Beta}(K'+d,M'+1-d)>q\}
$$

of the full moment. The moment itself and the bound on $r$ can be
estimated separately at the actual budgets.

## How the kernel checks it

For nonnegative integers $a,b$ write $T_{a,b}(x)$ for the upper
probability of a beta variable with density proportional to
$x^a(1-x)^b$. Fix $d$ and put $T=T_{a,b+d}$, $S=T_{a+d,b}$.
The ratio $H$ of the second density to the first is a positive
constant times $(x/(1-x))^d$. For $0\le p<1$ and $0\le q\le1$,

$$
 S(q)-S(p)\le H(p)(T(q)-T(p)).
$$

This follows by integrating the ordered densities on the interval
between $p$ and $q$, with the appropriate sign in either direction.
Use a subscript $+$ for the pair after increasing **one** of $a,b$
by one. The beta recursion at the common endpoint gives

$$
 S_+(p)-S(p)=H_+(p)(T_+(p)-T(p)).
$$

For example increasing $a$ gives
$T_+(p)-T(p)=p^{a+1}(1-p)^{b+d+1}/((a+b+d+2)\mathrm B(a+2,b+d+1))$,
where $\mathrm B$ is the beta integral. Increasing $b$ gives the
negative of the same numerator divided by
$(a+b+d+2)\mathrm B(a+1,b+d+2)$. Moving $d$ factors from $1-p$
to $p$ gives the displayed identity in either case.

Apply the first inequality to $S_+,T_+$ and add the identity.
Whenever $T_+(q)\le T(p)$, it follows that $S_+(q)\le S(p)$.
Choose an intermediate threshold with the required tail probability
at every intermediate pair, using continuity. Iteration proves the
claim with $a=K-1$ and $b=M-d$.

* [TailOrder](anc/Comparison/TailOrder.lean) proves the tangent bound
  and both equalities at the common endpoint by cross multiplication.
* [Quantiles](anc/Comparison/Quantiles.lean) proves the full rectangle
  comparison, called `Share.corner`.
* [TailCount](anc/Comparison/TailCount.lean) evaluates the needed beta
  tails by binomial sums. [CornerBill](anc/Comparison/CornerBill.lean)
  applies the upper share to the actual calibrated tree.
* [CornerBook](anc/Comparison/CornerBook.lean) combines the subtraction
  with the local cost inequalities and returns a bound on the difference
  of the two infima. A valid table is still needed for each region
  using this method.

In [the last 18-pass table](anc/Pass18From101.lean), one corner at
$(300,18)$ certifies the removal of at least $532993/10^6$ of the full
seventh moment for **every** capacity from 101 through 300. The
local cost inequalities and the resulting comparison are proved in
the same module. The range of this example is distinct from the
general rectangle comparison.
