# An exact root split along one comparator path

For all $k,R\ge1$, put $n=k+R$. The [calibrated dual](calibrated-dual.md) for $\operatorname{val}(k,n)$ can be restricted as follows, with no change in its infimum. Choose one comparator word $w$ ending in selection. For a word $p$, write $H_p(t)$ for its number of selections through time $t$.

* On the final-selection branch use only words with $H_p(t)\le H_w(t)$ for every $t$.
* On the final-rejection branch use only words with $H_p(t)\ge H_w(t)$ for every $t$.

Ordinary calibration at each cell still applies. With this restriction the branches are separately calibrated away from $w$. At a common earlier interior cell on $w$, their residuals may cancel. There is at most one such cell per time, and at most $\max(0,n-3)$ in all, since a shared interior cell must have $1\le a<k$, $1\le b<R$ and time $a+b$. If either $k$ or $R$ is one there are none. The [eight-to-nine proof](root-split-obstruction/README.md) demonstrates that forbidding cancellation everywhere can make the induction fail.

## Existence of the separator

For any bounded finite-support nonnegative reward law of positive mean, let $X$ have that law. Rescale it to have maximum at most one. Sample a uniform height $z\in(0,1)$ and use its [Bellman comparator](README.md#proof) $p(z)$ with layer $Q=\Pr(X>z)$. Its dual ratio is exactly that law's optimal online-to-prophet ratio. The number of preceding rejections at selection rank $j$ is the number of columns of row $j-1$ where the Bellman price is at least $z$. Thus each selection is delayed, or stays put, as the height decreases. In particular the prefix selection counts are nondecreasing in $z$ at every time.

At a visited vertex $(a,b)$ with $a,b>0$, the arriving edge is a selection precisely when $z\le d_{a-1,b-1}$, the price at the opposite corner of the square. Indeed exactly $b$ rejections precede the $a$th selection if this is its arrival edge, and fewer than $b$ precede it on a rejection arrival there. At the final vertex $(k,R)$ that price is $V_{1,1}-V_{1,0}=\mathbb E X$. Set $w=p(\mathbb E X)$ with the weak price convention above, including at the endpoint for a constant law. This comparator ends in selection. The two word support conditions now follow from monotonicity in height. Finite-support laws approximate the unrestricted infimum, so these restricted duals approach the value. Every restricted dual is ordinarily calibrated and gives the reverse bound. No optimizer attainment is required.

## The direction and size of cancellation

Use $I_s$ for a visit, $E_s$ for an arrival via selection (zero outside a visit), and $J$ for the indicator that the final edge is a selection. At a vertex visited on both branches the common prefix count must be exactly $H_w(t)$, so the vertex lies on $w$. If $w$ arrives there by selection, every visiting final-selection path must arrive by selection: its previous count is at most $H_w(t)-1$. If $w$ arrives by rejection, every visiting final-rejection path must arrive by rejection by the opposite prefix inequality.

Consequently any ordinarily calibrated law satisfying the two support conditions has
$$
 d_s=\mathbb E[J(E_s-QI_s)]
    =\min\{\mathbb E[JI_s(1-Q)],\ \mathbb E[(1-J)I_sQ]\}\ge0.
$$
Indeed $d_s$ is bounded above by both terms using $0\le E_s\le I_s$ and $\mathbb E E_s=\mathbb E[QI_s]$. The first deterministic arrival case gives equality in the first bound, the other case equality in the second. When just one branch visits, ordinary calibration gives $d_s=0$ and the formula also holds. The rejection-branch residual is $-d_s$. These formulas show precisely which coupling between the branches remains when searching for a horizon induction.

## Finite optimization at a prescribed separator

For each allowed word $p$ use its mass $m_p\ge0$ and first layer moment $0\le u_p\le m_p$. Normalize $\sum_p m_p=1$. Ordinary calibration means
$$
 \sum_p (m_p E_s(p)-u_p I_s(p))=0
$$
at every interior cell. The numerator $C=\sum_p u_p(k+\sum_s Z_s(p))$ is linear, with $Z_s$ indicating an arrival via rejection. For each word of positive mass take just the single layer $u_p/m_p$. This preserves the moments, the path support conditions and the numerator. Concavity of $B_{n,k}$ shows it maximizes the denominator given those moments. Thus, at trial ratio $r$, the exact test for a witness with ratio at most $r$ at this separator is feasibility of the displayed linear conditions together with
$$
 0< D=\sum_{p:m_p>0}m_p B_{n,k}(u_p/m_p),\qquad C\le rD.
$$
Here $D$ abbreviates a concave perspective sum, with a zero contribution at zero mass. For $r\ge0$ this is a convex feasibility test. The infimum of feasible ratios over finitely many final-selection separators is the unrestricted value. This reduction bounds the number of *coupled cells* in a branch induction; the explicit list of allowed words can still be exponentially large. The [general comparison](../uniform-lower-bound/reach.pdf) between these infima now follows by shortening a policy at the longer horizon.

**Why a single coefficient works.** Complete a shorter policy by taking every remaining offer if the number of offers left equals the number of open slots. Let $X_{a,b}$ be the probability that its $a$th take precedes its $b$th pass. These numbers come from one policy and are fixed across all comparator words and layers. If the final-selection branch contributes calibration error $d_{a,b}$, the final-rejection branch contributes $-d_{a,b}$. Their contribution to the expected cut is

$$
 X_{a,b}d_{a,b}+X_{a,b}(-d_{a,b})=0.
$$

Different coefficients on the two sides would leave the difference of the coefficients times $d_{a,b}$. The [proof in Section 4](../static-option/option.pdf) bounds each cut before averaging. The [four-value calculation](../static-option/anc/paths.py) has nonzero opposite errors at $(1,1)$. The policy can still use the entire observed history when deciding whether to take an offer.

For fixed capacity, the [mean-price crossings](../extremal/mean-separator.md) locate the separator turns at near-optimal ordinary laws. The [Lean proofs](deletion-coupling/lean/Separator.lean) verify the common-vertex and deterministic-arrival implications on binary paths. The height coupling and the duality argument are proved above.

Run `python3 branch-separator-check.py` to reconstruct the Bellman prices and layer cuts on 234 finite-law fixtures and check every calibration equation and residual formula with rational arithmetic.
