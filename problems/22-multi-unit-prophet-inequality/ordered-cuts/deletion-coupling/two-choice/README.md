# Deleting a rejection between two optimal two-choice flows

For each longer horizon $N=9,10,11$ at capacity two, **every pair** of optimal full-coverage flows at $N$ and $N-1$ admits a joint word representation in which deleting one rejection from the longer word gives the shorter one. In each case the deletion rank must depend on the word: no independent distribution over rejection ranks can realize even one optimal pair. These statements concern exact optimality at both endpoints. The previously certified [independent rank rule](../../rank-repair/family/README.md) achieves the weaker target of the longer ratio at the shorter horizon.

Write $u^L_{a,b}$ and $u^S_{a,b}$ for the probabilities of selection $a$ preceding rejection $b$. With $R=N-2$, the selection inequalities in the [coupling theorem](../README.md) reduce to $u^L_{a,b}\le u^S_{a,b}\le u^L_{a,b+1}$ for $1\le b<R$: subtracting the selection-row cumulative sums telescopes. The endpoint conditions outside these indices follow from the fixed row totals. The probability that rejection $b$ occurs after exactly $a$ selections is $u_{a,b}-u_{a+1,b}$, taking the exterior rows to be one and zero. Summing these masses over every rejection interval gives the other inequalities of the theorem.

The [exact replay](verify.py) uses the archived rational coordinate bounds enclosing all optimal flows at both horizons. It lower-bounds every required slack by taking the adverse endpoint independently in each term. For all three pairs every tested lower bound is positive. The coupling theorem then supplies the joint representation, allowing the path decompositions of the specified flows to be chosen.

For the independence obstruction let $w$ be the probability of deleting the first rejection. The first rejection of the shortened word is the old second one precisely on that deletion event. Independence would therefore require
$$
 u^S_{a,1}=(1-w)u^L_{a,1}+wu^L_{a,2}
$$
for both selection ranks. Solving these two equations for $w$ with outward coordinate bounds gives disjoint intervals at each horizon. For example, at $N=9$ the first rank requires $0.06721<w<0.06722$, whereas the second requires $0.07973<w<0.07974$. Running `python3 verify.py` checks disjointness with exact fractions before displaying decimal approximations.

These three couplings do not supply a rule for arbitrary $k,N$.

There is a quantitative separation as well. Let $E_a$ mean that selection $a$ falls between the first two rejections in the longer word. Its mass is $m_a=u^L_{a,2}-u^L_{a,1}$. In any exact coupling, the inferred interval for rank $a$ contains $\Pr(D=1\mid E_a)$, where $D$ is the deleted rank. If the joint law of word and rank lies at total variation distance $d$ from the product of its word marginal and any fixed rank law with first-rank probability $w$, testing the event $E_a\cap\{D=1\}$ gives $|\Pr(D=1\mid E_a)-w|\le d/m_a$. The distance between the two intervals is therefore at most $d(1/m_1+1/m_2)$. The verifier uses lower bounds on both masses to certify $d>10^{-5}$ at every listed horizon.

## When the deletion must be decided online

Prescribe the canonical Markov realization of the long flow: conditional on its current vertex its next decision uses fresh randomness and its specified selection probability. A deletion rule observes the successive decisions and may mark a rejection irrevocably when it occurs, using independent auxiliary randomness. At longer horizons 9 and 10, **every optimal pair admits such a rule**. At 11, **no optimal pair admits one** in this Markov model.

Here is the finite test. At long vertex $(a,b)$ let $X,S,Z$ be visit, selection and rejection masses. For $a<k$, let $s_{a,b}$ be the selection mass on which deletion has already occurred. The shorter selection marginal forces
$$s_{a,b}=u^S_{a+1,b}-u^L_{a+1,b}\quad(0<b<R),\qquad s_{a,0}=0,\quad s_{a,R}=S_{a,R}.$$
This follows by telescoping the masses moved back one column. All selected edges concerned have positive mass in the stored boxes. Write $v_{a,b}=s_{a,b}/S_{a,b}$. Since the next long decision is conditionally independent of the observed past, $v$ must also be the fraction of visits already marked. On the rejection edge from $(a,b)$ to $(a,b+1)$ the total marked mass after processing the decision must therefore equal
$$W=v_{a,b+1}X_{a,b+1}-s_{a-1,b+1},$$
with the second term zero at $a=0$. The test is $v_{a,b}Z_{a,b}\le W\le Z_{a,b}$. Necessity follows because existing marks persist. For sufficiency, mark the fraction $(W-vZ)/[(1-v)Z]$ of currently unmarked rejections, making no new mark if the denominator is zero. Induction on arrival time reproduces the marked visit fractions. At the last rejection the upper bound holds with equality by conservation and $v_{a,R}=1$. After exhausting the selection slots, any still-unmarked word marks its last rejection. The resulting selection-edge masses agree with the short flow, which determines its rejection edges by conservation.

Run `python3 causal.py` to test the inequalities over all enclosed optimal coordinates. At 11 draws the vertex with one past selection and five past rejections requires $W<0.337$, although the previously marked rejection mass already exceeds $0.361$. The earlier joint-word coupling remains available because it allows the deletion to depend on future actions. This obstruction addresses exact optimality at both endpoints. The weaker guarantee required by Problem 58 may allow other shorter flows.

## A gap in the two policy guarantees

For any canonical Markov eleven-draw flow and any causal rejection deletion, at least one of the two full-coverage ratios falls strictly more than $1/250000$ below its own horizon's optimum. In particular, starting with an optimal eleven-draw flow leaves a loss of more than $1/250000$ relative to the ten-draw optimum. The longer ratio remains a weaker transfer target.

To prove this, suppose both losses are at most $e=1/250000$. At each horizon let $l$ be its certified lower bound on the optimum. The flow then satisfies each archived ordered-cut inequality at trial ratio $l-e$: full coverage is bounded above by every ordered cut. Apply the archived nonnegative multipliers to these weaker inequalities to enclose every coordinate of both flows. This uses the same multipliers and unit-cube residual estimate as the exact-optimum replay. Substituting the widened boxes in the necessary causal constraint at $(1,5)$ still gives $vZ-W>1/1000$. This contradicts persistence of an existing mark. Run `python3 causal-gap.py` for the exact rational comparison.
