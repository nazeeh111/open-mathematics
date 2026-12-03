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
