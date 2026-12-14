# Adjacent horizons in the IID multi-unit prophet inequality

**ORdős Problem 58, 14 December 2026.** The adjacent comparison is strict for every capacity when the longer horizon is at least 160,000, and at every horizon for one through four choices. The [finite reduction](finite-reduction/) leaves a finite set of possible exceptions. The general question remains open in this investigation.

In the first row $N=T+1$, $M=N-k$ and $D=\sqrt{kM/N}$. The quantitative estimate assumes $k\ge5$ and $M\ge2$. The strict comparison for $N\ge160000$ includes the other cases by Corollary 1.2.

| Capacity and horizon | Comparison | Evidence |
| --- | --- | --- |
| $N\ge160000$, $D\ge90$ or $k\ge64M$ | $v_{k,N-1}-v_{k,N}\ge D/(10000M(N-1))$ | [Preprint](finite-reduction/transfer.pdf) · [Proof and certificates](finite-reduction/) · [LaTeX](finite-reduction/transfer.tex) · [Submission archive](finite-reduction/arxiv.tar.gz) · [Lean scope](finite-reduction/lean/) |
| $N\ge T+2$ with $T$ and $N-k$ sufficiently large | $v_{k,T}-v_{k,N}\ge (\sqrt k/25000)(1/T-1/N)$ | [Preprint](horizon-expansion/comparison.pdf) · [Proof and certificates](horizon-expansion/) · [LaTeX](horizon-expansion/comparison.tex) · [Submission archive](horizon-expansion/arxiv.tar.gz) · [Lean scope](horizon-expansion/lean/) |
| Both $k$ and $T+1-k$ sufficiently large | $v_{k,T+1}<v_{k,T}$ with a rescaled lower limit of at least $1/200$ | [Preprint](growing-budgets/transfer.pdf) · [Proof and certificates](growing-budgets/) · [LaTeX](growing-budgets/transfer.tex) · [Submission archive](growing-budgets/arxiv.tar.gz) · [Lean scope](growing-budgets/lean/) |
| Four selections, every $T\ge4$ | $v_{4,T}-v_{4,T+1}\ge1/(200(T+1)^2)$ | [Preprint](four-choice/four.pdf) · [Proof and certificates](four-choice/) · [LaTeX](four-choice/four.tex) · [Submission archive](four-choice/arxiv.tar.gz) · [Lean scope](four-choice/lean/) |
| Three selections, every $T\ge3$ | $v_{3,T}-v_{3,T+1}\ge1/(200(T+1)^2)$ | [Preprint](three-choice/three.pdf) · [Proof and certificates](three-choice/) · [LaTeX](three-choice/three.tex) · [Submission archive](three-choice/arxiv.tar.gz) · [Lean scope](three-choice/lean/) |
| Two selections, every $T\ge2$ | $v_{2,T}-v_{2,T+1}\ge10^{-3}/(T+1)^2$ | [Preprint](two-choice/transfer.pdf) · [Proof and certificates](two-choice/) · [LaTeX](two-choice/transfer.tex) · [Submission archive](two-choice/arxiv.tar.gz) · [Lean scope](two-choice/lean/) |
| One selection, every horizon | $v_{1,T+1}<v_{1,T}$ | [Scalar recurrence and balancing proof](single-unit.md) |
| Every capacity, from $k$ to $k+1$ draws | $v_{k,k+1}<v_{k,k}=1$ | [Three-atom argument](coupling/README.md#endpoint-pairs) |
| Every capacity, from $k+1$ to $k+2$ draws | $v_{k,k+2}<v_{k,k+1}$ | [Large capacities](near-capacity/README.md) · [Finite certificates](near-capacity/finite/README.md) · [Two-choice pilot](paper.pdf) |
| Every capacity, from $k+2$ to $k+3$ draws | $v_{k,k+3}<v_{k,k+2}$ | [Proof and exact replays](near-capacity/three-rejections/README.md) · [Paper](near-capacity/three-rejections/diagonal.pdf) · [Review](near-capacity/three-rejections/review.md) |
| Every capacity, from $k+3$ to $k+4$ draws | $v_{k,k+4}<v_{k,k+3}$ | [Proof, exact replays and Lean scope](near-capacity/four-rejections/README.md) |
| Every capacity, from $k+4$ to $k+5$ draws | $v_{k,k+5}<v_{k,k+4}$ | [Proof and exact replays](near-capacity/five-rejections/README.md) |
| All $1\le k\le T\le22$ | $v_{k,T+1}<v_{k,T}$ | [Complete coverage and exact replay](ordered-cuts/finite-search/horizon22/README.md) |
| Two choices, 17 to 18 draws | $v_{2,17}-v_{2,18}\ge0.0003188318$ | [Rational Bellman-potential certificate](extremal/beta-potentials/README.md) |
| Two choices, 50 to 51 draws | $v_{2,50}-v_{2,51}\ge0.0001033403$ | [Exact certificates](extremal/beta-potentials/long-range/) |
| Three choices, 45 to 46 draws | $v_{3,45}-v_{3,46}\ge0.0001393545$ | [Exact certificates and a rising individual law](extremal/beta-potentials/long-range/) |
| Two selections, from two through seven draws | $v_{2,T+1}<v_{2,T}$ for $2\le T\le6$ | [Exact word game](ordered-cuts/README.md) · [Five-to-four transfer](ordered-cuts/five-to-four/README.md) · [Rational intervals](ordered-cuts/six-and-seven/README.md) |

The [inverse-horizon expansion](horizon-expansion/) gives $v_{k,T}=\beta_k+k(1-\beta_k)/(2P_kT)+o_k(1/T)$ at each fixed capacity. Here $\beta_k$ is the limiting ratio and $P_k$ is the limiting prophet reward per draw of compact optimizers normalized to unit mean. A separate comparison for increments of at least two shows that **only finitely many pairs** $(k,T)$ can satisfy $v_{k,T}\le\beta_k$. Consequently $\inf_{T\ge k}v_{k,T}=\beta_k$ for every sufficiently large $k$. The expansion argument gives no explicit threshold. The [subsequent adjacent comparison](finite-reduction/) implies $v_{k,T}>\beta_k$ whenever $T\ge\max(k,159999)$. The first-order expansion alone leaves adjacent differences undetermined.

The [four-choice argument](four-choice/) tracks both possible changes of a signed extension of the skip probability. A first-order correction bounds the finite policy uniformly from 1,800 draws onward. Earlier comparisons use 1,796 integer enclosures and $v_{4,4}=1$. The limiting infimum is at least $0.89454$. An [exact example](four-choice/odds.py) rules out a transfer relying on dilation of tail odds with fixed layer means, even after optimizing the dilation.

The [three-choice argument](three-choice/) controls the cost of removing a rejection with a bound that works at every step size up to $1/9000$. Its finite calculation uses 8,997 integer enclosures, with $v_{3,3}=1$ separately. For $r_\infty=\inf_{n\ge3} v_{3,n}$ it gives $v_{3,n}-r_\infty\ge1/(200(n+1))$ and $r_\infty\ge0.87392$.

The [growing-budget proof](growing-budgets/) removes one rejection by changing the quantile rule and tracking the probability that the virtual rejection is still needed. It uses the joint history at the shared separator. The earlier tests below concern other deletion rules.

Deleting a rejection from the longer optimal policy gives the required shorter coverage outside an [explicit interval of quantiles](extremal/beta-potentials/deletion-window.md). [Exact joint bounds](ordered-cuts/deletion-coupling/uniform/README.md) show that uniform deletion fails inside that interval for every optimal two-selection flow at longer horizons 8 through 11. An [exact joint test](horizon-expansion/deletion.py) rules out uniform deletion for every optimal full-coverage three-choice flow at 100 draws. A [single choice of rank weights](ordered-cuts/rank-repair/family/README.md) repairs all four transfers for every optimal longer flow. For fixed capacity at least two and sufficiently large horizons, [only a bounded interval of scaled layers remains](extremal/beta-potentials/deletion-compact-window.md) for uniform deletion. The [scalar deletion test](extremal/beta-potentials/deletion-compact-window.md#exact-finite-shape-of-the-scalar-test) has one finite transition at each sufficiently large horizon for fixed capacity at least two. Giving the second rejection weight $3/2$ and the rest weight one yields a gain of at least $1/2500$ throughout. At two choices and longer horizons 9 through 11, [word-dependent deletion couples every pair of optimal flows](ordered-cuts/deletion-coupling/two-choice/README.md), while independent deletion ranks cannot realize an optimal pair. For the canonical Markov words, the rank can be chosen as decisions arrive at horizons 9 and 10; at 11 exact coupling requires access to future actions. Preserving even one exact Bernoulli layer [forces last-rejection deletion on every input word](ordered-cuts/deletion-coupling/single-layer-rigidity.md), which fails on the robust nine-draw optimum. A [coupling criterion](ordered-cuts/deletion-coupling/README.md) permits the deletion to depend on the word.

In the calibrated dual, splitting by the final decision [requires coupling along at most one comparator path](ordered-cuts/branch-separator.md) at every horizon. For fixed capacity the [conditional logarithmic reward law and separator crossings](extremal/mean-separator.md) locate the turns of this path. For two selections from eight to nine draws, [one shared cell is necessary and sufficient](ordered-cuts/root-split-obstruction/README.md) for a proof by this induction.

A [change to the highest body atom](extremal/atom-transfer/README.md) gives an explicit positive margin in the adjacent comparison. The [best extension preserving the short Bellman calls](extremal/atom-transfer/fixed-calls.md) requires only $k$ additional real variables.

[Sharp stability bounds](extremal/beta-potentials/stability.md) control the next-horizon ratio of every near-minimizing law and give exact order $s^{1+1/k}$ for the mixed-horizon deviation from its tangent. For $k>1$, the [leading coefficient and optimal tail shape](extremal/beta-potentials/leading-term.md) are explicit.

[Deleting one draw at the longer optimizer](extremal/beta-potentials/reverse-endpoint/README.md) strictly raises its ratio for every $N>k$. An announced mixture of the adjacent horizons has positive derivative at the longer endpoint. The shorter optimized endpoint remains undetermined in general.

Every [normalized minimizing sequence](extremal/uniqueness.md) converges to the same body and escaped mean. Its limiting ratio at the next horizon is strictly smaller for [one rejection through 100 short draws](one-rejection/transfer/README.md). [Independent review](extremal/uniqueness-review.md)

A [uniform finite-horizon bound](near-capacity/growing-rejections.md) guarantees at least a constant times $\sqrt R$ strict decreases among the first $R\le k$ steps. Infinitely many fixed rejection counts also give strict decrease for every sufficiently large capacity.

Here $v_{k,T}=\mathrm{val}(k,T)$. For every other adjacent pair the [thinning theorem](thinning.md) bounds any increase by $(k+1)/(2(T+1)^2)$. A violation would require $k\ge5$, $\max(23,k+5)\le T\le159998$, $kM<8100N$ and $k<64M$. The [general finite search](ordered-cuts/finite-search/README.md) also excludes the ten-choice step from 30 to 31 draws. [Research note (PDF)](adjacent-horizons.pdf) · [LaTeX](adjacent-horizons.tex) · [Verification scope and remaining question](adjacent-review.md)

For every fixed capacity, the [largest atom of the compact optimizer](extremal/top-frequency.md) has probability of order $N^{-2}$. The [successive upper levels](extremal/upper-band.md) have an explicit relative cumulative profile. The [optimal move of this atom](extremal/atom-transfer/optimal-top-move.md) leaves a fraction of order $1/N$ in place and reduces the adjacent trial slack by order $N^{-(k+1)}$.

The [nearby-horizon estimate](extremal/nearby-horizons.md) bounds the error from using one horizon’s optimizer at another and the negative part of its centered trial-slack curvature.

The [shorter prophet envelope](extremal/compaction/previous-horizon.md) quantifies the gain from removing the call constraints lost on deleting one draw. The [fixed-call correction bound](extremal/atom-transfer/extension-scale.md) quantifies the best adjacent improvement from every modification preserving the shorter Bellman calls in terms of the new prices and their distances to the old thresholds.

The [exact quantile oracle](quantile-oracle/README.md) checks a rational policy on the whole unit interval and gives a polynomial bit-time approximation theorem. For one selection, [one rejection deletion couples the optimal decision times](ordered-cuts/deletion-coupling/single-choice/README.md) at every pair of horizons. At every fixed capacity, [uniform deletion attains the longer target](extremal/beta-potentials/deletion-positive-layer.md) above the positive-body frequency and a small interval below it for sufficiently large horizons. The [terminal run calculation](ordered-cuts/deletion-coupling/terminal-run.md) rules out exact transfer to a shorter optimum by uniform deletion at all sufficiently large fixed capacities and horizons.

[Random block comparison and variation bounds](thinning-variation/README.md) give $|v_{k,n+1}-v_{k,n}|=O_k(n^{-2})$ at fixed capacity. Across all horizons the total variation is of order $k^{-1/2}$. The sum of all possible increases has upper bound $(1+o(1))/\sqrt{2\pi k}$.


The [companion paper](ordered-cuts/word-game.pdf) gives an exact rectangular recursion and dual for all capacities. Its [review and replay record](ordered-cuts/review.md) distinguishes the certified finite decreases from an obstruction to one projection method. [LaTeX source](ordered-cuts/word-game.tex)

The [one-rejection decision recurrence](one-rejection/recurrence.md) uses one scalar per time step. A separate [one-rejection characterization and rational certificate](one-rejection/README.md) places $v_{2,3}$ in $[0.9336531698,0.9336531699)$. A [compact finite-dimensional adversary](compact.md) gives an exact real-algebraic decision procedure for each specified pair. [Coupling obstructions](coupling/README.md) explain why optimizing independent thinning or matching prophet layers on individual laws falls short.

For every $k<T$, the [extremal-law analysis](extremal/README.md) shows that the infimum is unattained by ordinary laws. In the compact model, every optimizer has a positive escaped mean and the same mass at zero. The [one-choice result](extremal/single-unit-transfer/README.md) proves that each short-horizon compact optimizer itself has a strictly smaller ratio at the next horizon. The corresponding [multiple-choice error bound](extremal/increment.md) remains open. [Verification](extremal/review.md)

For fixed $r$ forced rejections, the [normalized worst-case regret](near-capacity/fixed-rejections.md) converges to the sharp additive regret of a bounded Poisson selection problem. The [finite error bound](near-capacity/fixed-rejections.md#a-logarithmic-first-moment-bound-for-near-maximizers) is of order $(1+\log N)/N$ for fixed $r$. Strict separation of the two- and three-rejection constants, followed by finite certificates, proves the third adjacent step at every capacity. A separate [support-size bound](extremal/support-size.md) shows that an ordinary-law sequence approaching the optimum at $k<T$ must allow at least $T+1$ atoms if its laws have finite support. [Rare-mean retuning](extremal/retuning.md) alone can fail on a fixed body.

For fixed capacity the [positive body frequency](extremal/positive-frequency.md) eventually decreases at every horizon. The [two-sided finite-to-limit estimate](extremal/finite-limit-error.md) bounds the absolute error by $O_k(1/T)$. Neither estimate settles every adjacent sign. [Review and replay](ordered-cuts/finite-search/review.md)

The Lean files cover specified steps. External peer review and a formal proof of the unrestricted conjecture remain outstanding.

## Earlier two-choice pilot

**Partial result, 2 December 2026.** For the optimal adaptive online reward relative to the expected sum of the two largest iid draws, the worst-case ratio falls strictly between horizons three and four:

$$\mathrm{val}(2,4)<0.908156<0.9328\le\mathrm{val}(2,3).$$

The right endpoint applies to every admissible law. The left endpoint comes from optimizing over every admissible policy on an explicit five-atom law. The values at either horizon need not equal these certificates. The universal adjacent-horizon question remains open here.

[Two-page paper](paper.pdf) · [LaTeX source](paper.tex) · [Exact finite characterization and single-unit baseline](characterization.md) · [Status audit](status.md) · [Review and replay](review.md) · [Pilot ceiling](PILOT.md)

The [three-draw proof](lower.md) uses a single quantile policy simultaneously across all reward levels. The [four-draw proof](upper.md) evaluates optimal Bellman decisions and the exact prophet benchmark. For fixed $r$ forced rejections, the [normalized worst-case regret](near-capacity/fixed-rejections.md) converges to the sharp additive regret of a bounded Poisson selection problem. Strict separation of the two- and three-rejection constants, followed by finite certificates, proves the third adjacent step at every capacity. A separate [support-size bound](extremal/support-size.md) shows that an ordinary-law sequence approaching the optimum at $k<T$ must allow at least $T+1$ atoms if its laws have finite support. [Rare-mean retuning](extremal/retuning.md) alone can fail on a fixed body.

For fixed capacity the [positive body frequency](extremal/positive-frequency.md) eventually decreases at every horizon. The [two-sided finite-to-limit estimate](extremal/finite-limit-error.md) bounds the absolute error by $O_k(1/T)$. Neither estimate settles every adjacent sign. [Review and replay](ordered-cuts/finite-search/review.md)

No external validation has been obtained.

The [calibrated branch extension](ordered-cuts/root-extension.md) gives an exact cost formula and a quantitative obstruction to retaining a near-optimal shorter witness.
