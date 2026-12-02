# Exact finite game on words for all capacities

Let $1\le k<n$, $m=n-k$. A word of length $n$ contains $k$ ones (selections) and $m$ zeros (rejections). Write $t_j(w)$ for the time of the $j$th one and $u_l(w)$ for the time of the $l$th zero. For two such words define
$$
H(w,p)=\#\{j:t_j(w)<t_j(p)\},\qquad
J(w,p)=\#\{l:u_l(w)<u_l(p)\}.
$$
Write $B_n(q)=\mathbb E\min(k,\operatorname{Bin}(n,q))$. For a trial ratio $r$, the following criterion is exact:
$$
\mathrm{val}(k,n)\ge r
\quad\Longleftrightarrow\quad
\exists\ \pi\in\Delta_{\binom nk}\quad
 kq+(1-q)\mathbb E_\pi H(W,p)+q\mathbb E_\pi J(W,p)
 \ge r B_n(q)\quad\text{for every word }p,\ 0\le q\le1.
$$
The same distribution $\pi$ must satisfy all the inequalities. The word is a representation of state and decision probabilities. Sampling a word in advance and blindly following its decisions would miss the online use of the observed value.

## Proof

Consider the rectangular array of states $(a,b)$ reached after $a$ selections and $b$ rejections. An optimal policy may fill its capacity. Once $a=k$ only rejections remain; once $b=m$ it takes all remaining draws. Every distribution of complete decision words induces a feasible flow: write $x_s$ for each state's visiting probability and $y_s$ for the mass leaving it along a selection edge. Conversely any feasible unit flow defines a word distribution by choosing a selection with probability $y_s/x_s$ at visited states of positive mass.

In the [exact quantile game](../characterization.md), the expected coverage of the best $q$ fraction is $\sum_s\min(y_s,qx_s)$. An optimal game policy can be assumed to take everything after the $m$th rejection: that change adds selections to its realized set on every quantile sample. Its flows then admit the representation above. Replacing each minimum by either of its arguments can only increase the sum. This proves necessity for the particular choices below. Exactness of the quantile game is [Jiang, Ma and Zhang, Theorem 4.4](https://arxiv.org/html/2205.00588v5).

For sufficiency, allow a set $I$ of interior states closed toward larger $a$ and smaller $b$. Include all states at $a=k$ in $I$, and put all states at $b=m$ outside $I$ (omit the terminal vertex). Form the cut expression $L_I(q)=\sum_{s\in I}y_s+q\sum_{s\notin I}x_s$.

Fix any admissible law $X$. Let $V_{t,j}$ be the optimal expected online reward with $t$ draws remaining and $j$ slots. At an interior state $s=(a,b)$ put $t=n-a-b$, $j=k-a$, and $d_s=V_{t-1,j}-V_{t-1,j-1}$. The [marginal interlacing proof](../thinning.md) gives
$$ d_{a,b+1}\le d_{a,b}\le d_{a+1,b} $$
whenever the displayed neighbors are interior. Thus, for every $z>0$, the states with $d_s\ge z$ form an admissible $I_z$ after adjoining the exhausted boundary. On the forced-selection boundary set $d_s=0$.

Integrate $L_{I_z}(\Pr(X>z))$ in $z$. An exhausted state contributes zero. At every other state its contribution is $y_s d_s+x_s\mathbb E(X-d_s)^+$. This is exactly the expected decrement in Bellman potential across the state's two edges:
$$
x_s V_{t,j}-(x_s-y_s)V_{t-1,j}-y_s V_{t-1,j-1}.
$$
On the forced-selection boundary the continuation values after accepting and after rejecting coincide since all remaining draws fit. The same identity applies there. At the exhausted boundary both endpoint potentials are zero. Summing telescopes to $V_{n,k}$ for **every** feasible flow. Nonnegativity permits the layer integral for unbounded integrable rewards. The corresponding integral of $B_n(\Pr(X>z))$ is the expected sum of the top $k$ draws. Consequently all the ordered cut inequalities imply the desired guarantee for this law and hence for their infimum.

To identify the cuts with words, let $c_j$ be the number of zeros before the $j$th one of $p$. The sequence $0\le c_1\le\cdots\le c_k\le m$ specifies exactly one cut by $(a,b)\in I$ if $b<c_{a+1}$. These are all the allowed interior cuts. On a path $w$, its $j$th selection is in $I$ precisely when $t_j(w)<t_j(p)$; its $l$th rejection is outside $I$ precisely when $u_l(w)<u_l(p)$. These equivalences include the forced boundary edges. Thus the path contributes $H+q(k-H+J)$, giving the stated criterion. Strict comparisons in both counts matter at tied positions.

## Checking the continuum of layers

For each $p$ put $h=\mathbb E H(W,p)$ and $c=k-h+\mathbb E J(W,p)$. A single convex constraint suffices for this word:
$$h\ge\max_{0\le q\le1}\{rB_n(q)-cq\}.$$
The derivative is $B_n'(q)=n\Pr(\operatorname{Bin}(n-1,q)\le k-1)$, by differentiating the binomial polynomial and telescoping. For $r>0$ the maximum occurs at an endpoint or the unique interior root of $rB_n'(q)=c$. This yields a finite convex feasibility problem in just the state flows, since $h,c$ are linear functions of them. There are $\binom nk$ cuts. Selecting arbitrary subsets of the $km$ interior cells instead would give $2^{km}$ candidate cuts.

Another check fixes the layer $q$ and follows independent Bernoulli($q$) decisions until one boundary is hit, then fills the word deterministically. In every interior cell this gives $y_s=qx_s$. The two terms of every cut agree there, and actual top-layer coverage equals the capped number of successes if coupled to fresh iid quantiles. Hence this flow attains equality $L_I(q)=B_n(q)$ for every comparator word at this particular $q$. Robustness requires a single flow across different $q$.

The exact finite program expresses the missing horizon comparison as a question about distributions on words with one extra rejection. Neither feasibility at an individual layer nor finiteness of the program determines its ordering across horizons.

## Reproducible checks and adjacent comparison

The [exact separation algorithm](separation.py) checks a rational word distribution and trial ratio with Python's standard library. For fixed $q$, minimizing the affine cut payoff is a shortest path on the $k$ by $m$ rectangle: appending the next selection adds $(1-q)$ times its probability of occurring strictly earlier under the proposed distribution, and appending a rejection adds the analogous $q$-weighted probability. The common initial cost is $kq$. Intersect the two minimizing lines at the endpoints of a layer interval and minimize again at the intersection. If the envelope there equals the two lines, linearity certifies each side. Otherwise the new line separates two smaller intervals. Finitely many lines are possible, and a strictly new segment occurs at every split. This finds every segment required for the lower envelope. Testing each returned line on the entire unit interval is equivalent to testing the envelope. Each slack polynomial is convex. With positive endpoints it is negative somewhere exactly when it has two distinct interior zeros; the evaluator counts them by Sturm's theorem. At a zero endpoint it uses the one-sided derivative. Run `python3 separation.py` for the three-draw pilot replay.

For two selections the [five-to-four certificate](five-to-four/README.md) proves a decrease of at least $7/10000$ from four draws to five. It verifies the transfer for every distribution over long words. The [dual formulation and deletion identity](projection.md) give a sufficient condition for continuing this comparison to general horizons. The [Lean proof](lean/README.md) checks the conservation and telescoping step for all sizes. The equivalence of the word game with the stochastic model, the grid ordering, and the integration over layers have written proofs.

The [local rectangle recursion](rectangle.md) uses one entry per selection–rejection pair. Its [calibrated dual](calibrated-dual.md) gives an exact finite-support adversary with one mean constraint per cell. A [relative error bound](finite-precision.md) explains how a finite grid can certify the direction at a specified unequal pair. For two selections the [rational intervals](six-and-seven/README.md) prove strict decrease through seven draws. A [seven-draw obstruction](seven-to-six/README.md) shows that uniformly deleting a rejection can lower a particular distribution's guarantee even though the two optimized values have the required ordering.
