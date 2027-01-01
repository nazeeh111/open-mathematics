# Why two selection budgets suffice

A [table for the random clock](integers.md) describes how to pay for the
effect of a missing offer. Its price at a decision depends on the chance
of taking the offer. **A table can be reused when the number of places
changes.** Only the total expected charge has to be reconsidered. For
the power prices used here, it is enough to do this at the two ends
of a range of capacities.

This result is conditional on the local tests of the table. The proof
covers every integer in the range and all larger pass budgets. The
proof of the endpoint rule never enumerates those integers.

## Fixing a table

Let $K$ denote the actual number of places, $M$ the pass budget in the
longer game and $N=K+M$. Fix a reference budget $P\ge18$ and consider
$M\ge P$. Write $R$ for the reference number of places used to design
the table. At a decision with take probability $p$, the price is

$$
 \frac{1-p}{M}\,\mu\left(\frac{Mp}{R(1-p)}\right)^{j+1}
$$

with $\mu\ge0$ and $0\le j<P$. Here $R>0$ stays fixed. Using $K$ as
the unit and replacing $\mu$ by $\mu(K/R)^{j+1}$ leaves this price
unchanged. It also preserves the initial line test, by a change of
variable. This is [the price identity](anc/Comparison/Reprice.lean).
The calibrated policy itself is chosen anew for each $K,M$.

Let $F$ be the bound supplied by the table before expected prices
are added, including the total allowance for the time intervals.
Define

$$
 D(K,M)=\sqrt{\frac{KM}{K+M}},\qquad
 H(K,M)=D(K,M)c\left(\frac{D(K,M)}M,\frac{D(K,M)}K\right),
$$

where $c$ is the stopped-loss polynomial from the paper,

$$
 c(d,e)=0.15265+0.1175e-0.015e^2-0.1de-0.103d^2 .
$$

For $K\ge5$ the longer policy's loss $K(1-v_{K,N})$ exceeds $H(K,M)$.
The price moment in [the power calculation](../monotonicity/lean/Prophet58/DilationBill.lean)
therefore bounds the expected charge by

$$
 (K-H(K,M))Q(K),\qquad
 Q(K)=\frac{\mu}{R}\prod_{i=1}^j
       \left(\frac{K+i}{R}\frac{P}{P-i}\right).
$$

Indeed the normalized moment contributes
$\prod_{i=0}^j(1+i/K)/(1-i/M)$. Replace $M$ by $P$ in this upper
bound and multiply by $\mu(K/R)^{j+1}(1-H/K)$.
The factor $K$ cancels. In particular **the same $Q$ works for
every $M\ge P$**. The empty product is one.

## The two checks

Take endpoints $5\le A\le B$ and a desired saving $s\ge0$ in units
of $D$. For $i=A,B$ write $D_i=D(i,P)$. Find lower bounds
$L_i\le H(i,P)$ such that $0\le A-L_A\le B-L_B$. Check

$$
 sD_i\le L_i,\qquad F+sD_i+(i-L_i)Q(i)\le L_i,\qquad i=A,B.
$$

**Conclusion.** If the local table passes, for every integer
$A\le K\le B$ and $M\ge P$,

$$
 v_{K,N-1}-v_{K,N}>\frac{sD(K,M)}{M(N-1)} .
$$

With $s=0$ this gives strict decrease by the strictness of the
stopped-loss bound. With $s=1/400$ it gives the quantitative claim.
The [separate weak comparison](anc/Comparison/LawClock.lean) can
also use a non-strict estimate on the loss.

## Proof

For fixed $P$, use $x=D(K,P)$ as the coordinate. The two identities
that make this work are

$$
\begin{aligned}
 K&=\frac{Px^2}{P-x^2},\\
 H(K,P)&=0.1175+(0.15265-0.07/P)x
       -0.1175x^2/P-0.015/x-0.018x^3/P^2 .
\end{aligned}
$$

The second follows by substituting $x/K=1/x-x/P$ in $c$.
On $0<x<\sqrt P$ the first expression is convex and increasing,
the second concave. The [formal proof](anc/Comparison/CapacityChord.lean)
uses products and squares.

Choose weights at $A,B$ whose average of $D_A,D_B$ equals $x$.
Write a bar for this weighted average. Convexity and concavity give

$$
 K\le\overline i,\qquad H(K,P)\ge\overline L .
$$

The function $Q$ is a product of nonnegative increasing affine
functions, hence increasing and convex. In particular
$Q(K)\le\overline Q$. Also the two numbers $i-L_i$ are nonnegative
and ordered in the same direction as $Q(i)$. It follows that

$$
 (K-H(K,P))Q(K)\ \le\
 \overline{(i-L_i)}\,\overline Q\ \le\
 \overline{(i-L_i)Q(i)} .
$$

The last inequality is the nonnegativity of the covariance of
two ordered pairs. If the weight on $B$ is $t$, that covariance is
$t(1-t)((B-L_B)-(A-L_A))(Q(B)-Q(A))$.
Averaging the two checks proves both inequalities at $K$ with $H(K,P)$
in place of the endpoint bound. See [the product proof](anc/Comparison/CapacityPrice.lean)
and [the interpolation](anc/Comparison/CapacityRange.lean).

Finally $D(K,M)$ and $H(K,M)/D(K,M)$ are nondecreasing in $M$
on this range by the [coordinate bounds](anc/Comparison/Scale.lean).
The second quantity is at least $s$ at $M=P$. Thus both $H$ and
$H-sD$ are nondecreasing. The comparison remains valid with $M$
in place of $P$. Apply the clock and the signed comparison.

[The last step in Lean](anc/Comparison/CapacityTransfer.lean) allows
arbitrary independent seed laws at the two horizons. The [endpoint
arithmetic](anc/Comparison/EndValues.lean) uses a lower bound on $D_i$
in the loss calculation and an upper bound in the saving. These
bounds can be checked by squaring integers.

## Starting a little earlier

Keep the same table and choose $18\le Q\le P$ with $j<Q$.
The scalar test can be made at the smaller starting budget $Q$
if we replace $\mu$ there by $\mu(P/Q)^j$.

To see why, fix the actual pass budget $M\ge Q$. Run the clock
bound for $L=\max(M,P)$ and retain only the steps through $M$.
On the steps that require payment, the two nonnegative branch terms
have sizes $a<b$. The gain from the best split at budget $L$ is
$b(a/b)^L$. This can only increase when $L$ decreases to $M$.
The upper bound at the end of the shorter walk is no larger since
the clock bounds are nondecreasing in the pass index. See
[the shortening rule](anc/Comparison/ShorterBudget.lean).

The charge still uses $L$ as its budget parameter. At a given
probability $p$ that charge is
$\mu L^j p^{j+1}/(R^{j+1}(1-p)^j)$. Since $L/M\le P/Q$, the new
coefficient at $M$ pays for it. The power is $j$ because the price
had a factor $1/L$. The moment bound then uses $Q$ as the lower
budget, exactly as before. [The price comparison](anc/Comparison/Borrow.lean)
and [the transfer](anc/Comparison/BorrowRange.lean) use the calibrated
policy for the actual game throughout.
