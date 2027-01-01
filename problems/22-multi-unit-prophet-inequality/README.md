# Adjacent horizons in the IID multi-unit prophet inequality

**ORdős Problem 58, revised 1 January 2027.** The [consolidated computer-assisted proof](horizon-comparison/comparison.pdf) gives strict decrease for every integer $1\le k\le T$. Each horizon has its own infimum over known nonnegative i.i.d. laws of finite positive mean.

The unrestricted result is an author claim in an unrefereed preprint. Frontier's review concerns the [two-choice theorem](two-choice-kernel/) only. The [Lean proof of that theorem](monotonicity/lean/Prophet58/PairComplete.lean) covers the infimum over laws. Other formal results have their own verification records below. The general proof uses additional integer calculations outside Lean.

[Start with the argument](horizon-comparison/) · [Source archive](horizon-comparison/arxiv.tar.gz) · [What was checked](horizon-comparison/review.md) · [Correction to the second calculation](horizon-comparison/correction.md)

$$
\mathrm{val}(k,T)-\mathrm{val}(k,T+1)>
\frac{1}{400T}\sqrt{\frac{k}{(T+1)(T+1-k)}} .
$$

### Why the allowed laws matter

The horizon comparison can reverse even with a fresh optimization
at each horizon. Restrict the laws so that any two distinct positive
finite odds of exceeding reward levels differ by a factor of at least
16. There is no support size limit. With nine places the worst
guarantee in that class goes **up** by more than $1/400000$ from
23 to 24 offers. [Section 8](horizon-comparison/comparison.pdf#page=17)
gives a three-value witness for 23 draws and a rule for every
eligible law in the class at 24. [Check the inequalities](horizon-comparison/anc/spacing.py).

A proof for the full class has to allow enough changes in the law.
Nondecreasing changes to rewards, conditioning on an interval and
taking an order statistic of independent copies all preserve this
particular restriction.

### Start with two slots

Imagine seeing four offers in order. Each is drawn independently from the same distribution, which you know in advance. You must decide on the spot whether to keep each one, and you can keep at most two. Compare your **expected total** with the expected sum of the best two offers seen in hindsight.

* With four offers, one rule based on the known distribution earns **at least 90.1%** for every eligible distribution.
* With five offers, the values $0,5,7,35$ with probabilities $8/20,7/20,4/20,1/20$ bring even the optimal rule **below 90%**.

This already compares two worst-case guarantees. For a single fixed law the ratio can move in the opposite direction. With equal probabilities on $0,1,2$, it rises from $117/125$ to $16/17$. [Work through the rule](adaptive-mesh/#a-four-draw-policy) or [see the exact bounds and their Lean proof](adaptive-mesh/four-five/).

### Can one distribution stay below the old guarantee?

**Ten consecutive extra draws are possible. Eleven are impossible.** This holds for two choices and all sufficiently large starting horizons $n$. Keep the guarantee at $n$ as the benchmark. A single finite distribution puts the best possible online score below it at exactly $n+1$ through $n+10$. Even a distribution with unbounded rewards cannot reach or fall below it at both $n+1$ and $n+11$.

![The first construction covers one through five extra draws, with a minimum at three. Constructing the law three draws later covers one through ten, with a minimum at six.](nearby-law/horizons.svg)

The original comparison allows a new distribution each time. Its worst-case guarantee keeps decreasing. [See why ten is the limit](nearby-law/nearby.pdf#page=20) or [try a bag of twelve tickets](nearby-law/#try-it-with-twelve-tickets) with a [Lean proof at every test horizon](nearby-law/anc/Tickets.lean). [Source](nearby-law/nearby.tex) · [Package](nearby-law/arxiv.tar.gz) · [Verification](nearby-law/review.md)

### How much can you gain with one fewer offer?

The sharp two-choice guarantee rises from **89.1850%** with five offers to **90.6881%** with four. The [illustrated paper](optimal-splitting/shorten.pdf) asks how much of that gain you can recover by adapting the five-offer rule. It keeps the same decision tree and changes which cutoffs you use when you still owe a simulated pass.

![The beta split recovers 49.76% of the available gain. Sorting at one slot and one pass recovers 50.24%. Sorting throughout recovers 52.40%.](optimal-splitting/share.svg)

The best split on this tree guarantees **89.9726%**. To get the full four-offer guarantee you need more freedom. [Read the worked example](optimal-splitting/) or [check both infima independently](optimal-splitting/anc/brackets.py).

**Can a small change clear 90%?** Before any offers arrive, switch with probability 1% to a rule that takes the first two offers in the top fifth of the known distribution. Otherwise use the shortened rule with mean cutoffs. This guarantees **90.0369%** after rounding. Switching to the top 17% instead can fall just short of 90%. [Try both cutoffs](static-option/#try-the-two-cutoffs) or [read the four-figure proof](static-option/option.pdf).

### What Lean checks

The [two-choice replay](two-choice-kernel/kernel/) checks 117 modules in the Lean kernel, ending with the statement in terms of observable decisions and the two infima. The proofs now cover every horizon for $k\le4$ and for $k\ge1500$. They also cover every capacity when the longer horizon is at least 24,245. The [earlier reduction](horizon-comparison/anc/Row18.lean) also covers every capacity at 18 passes and every $k\ge 8M+108$ when $M=T+1-k\ge18$. The [current reduction](horizon-comparison/anc/ClockSixtyFiveScope.lean) leaves **11,295,090 pairs** for weak and strict decrease. The coefficient $1/400$ has its own [formal range](horizon-comparison/review.md#the-quantitative-bound).

[One verified table](horizon-comparison/credit.md) proves strict decrease for 59 through 68 places and at least 6,200 passes. It also covers 61 through 66 places starting at 6,100 passes. With 63 through 66 places and at least 6,200 passes it proves the full $1/400$ bound.

The [kernel replay records](horizon-comparison/review.md) cover the article input, the formal reduction and the [ordered comparison](horizon-comparison/order.md). This last argument accounts for how a larger selection budget changes the probability of taking an offer. The local estimates needed to apply it everywhere remain open. [Exact remaining work](horizon-comparison/review.md#what-would-close-the-formal-gap)

To look up a case, run `python3 -I -B horizon-comparison/audit/cases.py 5 22` in this directory. Replace 5 with the number of slots and 22 with the shorter horizon. The program identifies a Lean theorem or checks the recorded cost bounds from the first and corrected second implementations. Run without numbers to check coverage of the entire reduction.

### How the comparison works

Write $N=T+1$ for the longer horizon and $M=N-k$ for the number of offers a rule can pass over if it fills all $k$ slots. The shorter game allows one fewer pass. Put $r=v_{k,N}$ and $D=\sqrt{kM/N}$.

**Simulate a pass.** For $M\ge2$ the [threshold dual](threshold-duality/) gives one rule that guarantees the fraction $r$ of the longer prophet's expected total for every eligible law. The rule uses each offer's quantile under its known law, breaking ties at random. The [shorter policy](monotonicity/monotonicity.pdf) sometimes records a pass **before drawing** an offer. This uses up a pass in the simulated game and saves one draw in the real game. If a skip is still due when all remaining selections are mandatory, the shorter policy can leave one slot unused. If the slots fill first, the remaining offers do not matter.

**Keep the two outcomes together.** Given just the sequence of takes and passes so far, let $y/M$ be the probability that the skip is still due. This sequence makes no distinction between a real pass and a simulated one. Both possible next decisions start with the **same** $y$. Different sequences that leave the same numbers of slots and passes can have different values of $y$.

<details>
<summary>See the update and an example with two slots</summary>

Start at $y=M$. Let $\alpha$ be the probability of a take and $\eta=1-\alpha$ the probability of a pass in the longer rule. If $y\ge\eta>0$ and the skip is still due, use it now with probability $\eta/y$. The new states $w$ on a take and $z$ on a pass satisfy

$$
y=\alpha w+\eta(1+z),\qquad z=(M-1)(w/M)^{M/(M-1)}.
$$

Given the sequence so far, the probability of skipping now is $(y/M)(\eta/y)=\eta/M$. This explains the extra $\eta$ in the first equation. If $y<\eta$, use the skip whenever it is still due and set both new states to zero. The [dual calculation](uniform-lower-bound/reach.pdf) in Section 2 combines the two continuations using this one incoming state.

For example, let $k=M=2$ and $\alpha=1/4$ at each interior decision. The real-draw cutoff changes too. At the first decision the skip probability is $3/8$. On a real draw take the top $2/5$ of the distribution, so the overall probability of a take is $(5/8)(2/5)=1/4$.

A take followed by a pass leaves $y=1$. A pass followed by a take leaves $y=2/3$. Either way one slot and one pass remain, but the probabilities of still owing the skip are $1/2$ and $1/3$. The [exact example](monotonicity/audit/prefix.py) checks every path and shows what fails if we use one history's continuation for the other. This example illustrates the update alone.

</details>

**Compare the infima.** Set $C=k(1-r)$. Let $Z$ be the expected value of $y$ when mandatory selections begin, counting zero if the slots fill first. Write $V$ for optimal expected online reward and $P$ for the expected sum of the best $k$ offers. For every law $F$ of mean $\mu$ in the shorter game, the comparison gives

$$
M V_{k,T}(F)\ge M r P_{k,T}(F)+\mu(C-Z).
$$

Where the proof gives $C-Z>D/400$, dividing by $MP_{k,T}(F)$ and using $0<P_{k,T}(F)\le T\mu$ gives a common margin. It survives the infimum over **all** shorter laws because the longer rule, $C$ and $Z$ were fixed first.

$$
v_{k,T}-r\ge \frac{C-Z}{MT}>\frac{D}{400MT}.
$$

**Where to check each case.** Use the first matching row for the bound at the top of this page. Section numbers refer to the [consolidated paper](horizon-comparison/comparison.pdf).

| Parameters | Verification |
| --- | --- |
| $k=2$, every $T\ge2$ | Section 4. [Two-choice proof](two-choice-kernel/) and [stronger estimate in Lean](uniform-lower-bound/anc/Check.lean) |
| $k\le4$, $M\le12$, $k\ge44M$ or $D\ge73$ | Section 4, including $M=1$. [Lean theorem](monotonicity/lean/Prophet58/ReachComplete.lean) and [dependency reports](uniform-lower-bound/verified/lean.txt) |
| $M\le3000$, or both $k\le15$ and $M\le6000$ | Proposition 5.4. [Rectangle data](uniform-lower-bound/anc/rectangles.txt) and [both calculations](horizon-comparison/review.md) |
| All other pairs | Proposition 6.2. They have $D<73$ and either $M\ge6001$ or both $k\ge16$ and $M\ge3001$. [Region data](uniform-lower-bound/anc/bands.txt) and [both calculations](horizon-comparison/review.md) |

The last two rows bound the cost over whole ranges of parameters. Separate checks work directly with laws and policies in [162 adjacent comparisons](uniform-lower-bound/audit/finite.py) and [41 two-sided tests under reward caps](bounded-witnesses/).

### Consequences and further results

For every capacity the all-horizon infimum equals the limit $\beta_k$, and
$$
v_{k,T}>\beta_k+\frac{\sqrt{k}}{200T(1+\sqrt{1-k/(T+1)})}.
$$

[Section 9](horizon-comparison/comparison.pdf#page=20) shows that
$1+\lceil80\sqrt{(n-1)(n-k)/k}\rceil$ reward values suffice to put
the optimal ratio at $n>k$ draws below the unrestricted guarantee at
$n-1$. The interpolation estimate holds uniformly in both budgets.
A [rational solver](horizon-comparison/anc/layers.py) gives bounds
on the all-horizon infimum to any prescribed accuracy. Its
[finite-prefix option](horizon-comparison/review.md#rational-bounds-for-every-horizon)
works independently of monotonicity.

<details>
<summary>Finite witnesses, upper bounds and leading constants</summary>

For a fixed number $k$ of selections, the [minimum support size](list-length/list.pdf) of a law whose $n$-draw ratio beats $v_{k,n-1}$ has order $n$. Uniform lists sampled with replacement require order $n^2$ entries for every fixed $k\ge2$, and asymptotically $\beta_1 n^3$ for one selection. [Lean](list-length/anc/Check.lean) proves sufficiency of every length $L\ge12n^2$ for two choices at every horizon. At a **fixed** horizon the list-length comparison behaves differently. With one selection the infimum decreases strictly from length two. For $2\le k<n$ it increases from $L$ to $L+1$ for infinitely many $L$. [Exact example](list-length/verified/example.txt) · [LaTeX](list-length/list.tex) · [Source archive](list-length/arxiv.tar.gz) · [Verification](list-length/review.md)

For $n>k$ the [finite-witness theorem](bounded-witnesses/height.pdf) gives an ordinary law with at most $k(n-k)+2$ reward values and optimal ratio strictly below $v_{k,n-1}$. At fixed $k$ the infimum of sufficient caps on the maximum reward relative to the mean has order $n^{1+2/k}$. For two choices [Lean](bounded-witnesses/anc/Check.lean) verifies sufficiency of $7n^2$ at every horizon. [Two-sided certificates](bounded-witnesses/verified/witness.txt) locate 41 critical caps to within $10^{-20}$. With two selections in 42 draws, 178 is the least sufficient integer cap. The [uniform lists](bounded-witnesses/verified/lists.txt) use integer rewards. Section 8 constructs a list and a policy certifying each adjacent comparison in time polynomial in $n$. [LaTeX](bounded-witnesses/height.tex) · [Source archive](bounded-witnesses/arxiv.tar.gz) · [Verification](bounded-witnesses/review.md)

The [proof with coefficient $1/400$](uniform-lower-bound/) uses a single convex charge for the two-choice calculation. The [direct Lean application](uniform-lower-bound/anc/Check.lean) covers $k\le4$, $M\le12$, $k\ge44M$ or $D\ge73$, with $N=T+1$, $M=N-k$ and $D^2=kM/N$. The [two arithmetic replays](uniform-lower-bound/verified/) check the remaining cost estimates. An exact example at $(k,T)=(5,21)$ shows why omitting the charge can invalidate the comparison of intermediate bounds. [LaTeX](uniform-lower-bound/reach.tex) · [Source archive](uniform-lower-bound/arxiv.tar.gz) · [Review](uniform-lower-bound/review.md)

The [stopped-moment proof](stopped-moment/) gives a strict lower bound on the longer-horizon loss and a direct dual comparison valid for every shorter law. Lean verifies these two ingredients. The [earlier bound with coefficient $23/20000$](stopped-moment/review.md) uses the earlier estimates for the cost of deleting a draw. [LaTeX](stopped-moment/moment.tex) · [Source archive](stopped-moment/arxiv.tar.gz)

The [verification record](monotonicity/review.md) distinguishes the analytic proof, exact computations, separate replays and [Lean results](monotonicity/lean/).

The [matching upper bound](uniform-differences/bounds.pdf) gives the order of the decrease throughout the parameter range. With $N=T+1$, $M=N-k$ and $D=\sqrt{kM/N}$,

$$
\frac{1}{400}<\frac{MT}{D}(v_{k,T}-v_{k,N})\le 2.
$$

The [Lean application](uniform-differences/anc/Check.lean) proves the **upper** inequality at every horizon and capacity. The lower inequality uses the general computer-assisted argument. A stopped martingale gives a limsup at most $1/\sqrt{2\pi}$ as $\min(k,M)\to\infty$. [LaTeX](uniform-differences/bounds.tex) · [Source archive](uniform-differences/arxiv.tar.gz) · [Reproduction](uniform-differences/) · [Verification](uniform-differences/review.md)

When the numbers of selections and rejections both diverge, the [large-capacity paper](gaussian-limit/limit.pdf) gives a single leading constant. For $D=\sqrt{k(N-k)/N}\ge4$ the bounds are

$$
-1.85\sqrt D\le k(1-v_{k,N})-\kappa D\le2.85\sqrt D,\qquad 0.15535<\kappa<0.1575.
$$

The paper characterizes the optimizer, estimates weighted averages of adjacent drops and studies the large-capacity behavior of the fixed-capacity expansion. The [formal proof](monotonicity/lean/Prophet58/VirtualComplete.lean) covers the finite comparison used to reach the Brownian problem. [LaTeX](gaussian-limit/limit.tex) · [Source archive](gaussian-limit/arxiv.tar.gz) · [Reproduction](gaussian-limit/) · [Scope and verification](gaussian-limit/review.md)

</details>

<details>
<summary>Earlier comparisons, individual laws and other selection budgets</summary>

For $N=n+1\ge130000$ the [long-horizon theorem](long-horizons/time.pdf) proves, for every $1\le k\le n$,

$$
v_{k,n}-v_{k,n+1}>\frac{1}{500n}\sqrt{\frac{k}{N(N-k)}}.
$$

The [Lean proof](monotonicity/lean/Prophet58/ChannelComplete.lean) gives an equivalence between the full weak comparison and its restriction to a specified set of 383,369,970 pairs. The general mathematical proof covers that finite set using separate numerical estimates. [LaTeX](long-horizons/time.tex) · [Archive](long-horizons/arxiv.tar.gz) · [Reproduction](long-horizons/) · [Verification](long-horizons/review.md)

The [additive comparison](additive-comparison/additive.pdf) identifies the virtual minimum in the Brownian analysis with the largest additive prophet gap $A$ for rewards in $[0,1]$. Write $C=k(1-v_{k,N})$, $M=N-k$ and $D=\sqrt{kM/N}$. The difference $C-A$ is nonnegative and $O(M/N)$ uniformly. As $D\to\infty$,

$$
\frac{N(C-A)}{M}\longrightarrow\omega>0,\qquad
A_{k,N}-A_{k,N-1}\sim\frac{\kappa kD}{2MN}.
$$

The [Lean application](additive-comparison/anc/Check.lean) proves the finite minimum under convex order and relates its zero set to the infimum over all admissible laws. The [exact checks](additive-comparison/verified/check.txt) give a strict local minimum of the scaled difference at four draws with two slots. [LaTeX](additive-comparison/additive.tex) · [Archive](additive-comparison/arxiv.tar.gz) · [Reproduction](additive-comparison/) · [Scope](additive-comparison/review.md)

The [optimal-flow paper](adjacent-optimizers/turn.pdf) proves uniqueness and stability for two selections at every horizon. Deleting one rejection can match both optimal edge flows through 41 draws. At 42 draws the longer optimum saves both selections until the last two draws more often, and no deletion can match the shorter optimum. [Lean](adjacent-optimizers/anc/Check.lean) · [LaTeX](adjacent-optimizers/turn.tex) · [Source archive](adjacent-optimizers/arxiv.tar.gz) · [Verification](adjacent-optimizers/review.md)

The [deletion coupling](rejection-rank/rank.pdf) shortens an optimal decision word by one rejection, preserving every selection. For $N=k+M$ and $D^2=kM/N$, the mean total variation from a uniform rejection is at most $2\sqrt{\min(k,M)}/M$. As both budgets grow it is asymptotic to $cD/M$ with $0.29708732<c<0.29708733$. [Exact tests for five selections](rejection-rank/verified/) separate the best word-dependent and word-independent rank laws. [Lean](rejection-rank/anc/Check.lean) · [LaTeX](rejection-rank/rank.tex) · [Source archive](rejection-rank/arxiv.tar.gz) · [Verification](rejection-rank/review.md)

The [signed Gaussian comparison](skew-correction/skew.pdf) gives a [Lean proof](skew-correction/anc/Check.lean) of strict decrease whenever $kM\ge625N$, where $N=n+1$ is the longer horizon and $M=N-k$. The combined proof covers every capacity for $N\ge24{,}245$ or $M\ge23{,}603$. Its exact finite reduction has 12,743,538 pairs. The [partition in Lean](skew-correction/audit/Families.lean) and the [integer audit](skew-correction/review.md#how-the-two-cost-calculations-cover-the-finite-set) match those pairs to the two separate arithmetic replays of the all-horizon proof. [LaTeX](skew-correction/skew.tex) · [Source archive](skew-correction/arxiv.tar.gz) · [Verification](skew-correction/review.md)

The [rescaling theorem](rescaling/rescale.pdf) gives a [Lean proof](rescaling/anc/Check.lean) of strict decrease for every capacity from $N=58{,}616$ or $M=56{,}000$, and earlier in 79 specified capacity bands. It removes 228,572,088 pairs from the previous formal reduction, leaving 145,319,847 pairs before applying other estimates. This count refers to the reduction in that paper. The all-horizon proof above uses the two general cost computations. [LaTeX](rescaling/rescale.tex) · [Source archive](rescaling/arxiv.tar.gz) · [Verification](rescaling/review.md)

The [cutoff thresholds](cutoff-transitions/cutoffs.pdf) determine exactly how long the two-choice comparison works using just the true cutoff and the two budgets. The sufficient test for a prescribed margin first fails at 34 draws, and the test for strict decrease first fails at 39. The original infima continue to decrease. A geometric comparison controls finite selection budgets and gives an explicit compound Poisson error after taking the supremum over budgets. [Lean](cutoff-transitions/anc/Check.lean) also verifies the quantitative bound for every capacity with at most 17 rejections. [LaTeX](cutoff-transitions/cutoffs.tex) · [Source archive](cutoff-transitions/arxiv.tar.gz) · [Verification](cutoff-transitions/review.md)

The [finite reduction in Lean](monotonicity/lean/MARGINS.md) proves strict decrease outside a set of exactly 373,891,935 pairs. This gives strict comparison at every capacity from 127,551 draws and at every horizon for 22,496 or more selections. A nondecrease would force a specific error in both cost records and rule out a local certificate. The [direct application](monotonicity/lean/CheckMargins.lean) includes seeded policies. The two general cost bounds still use the [independent computations](uniform-lower-bound/review.md) outside Lean.

The [affine recursion](cutoff-envelope/lines.pdf) keeps the selection and rejection budgets and allows a charge at every decision. The [Lean proof](cutoff-envelope/anc/Check.lean) applies one calibrated tree to both original infima and verifies three exact finite examples. At two choices and 160 draws, using the true cutoff alone overestimates the cost by enough to lose the comparison. The sharp asymptotic coefficient for the uncharged relaxation over arbitrary cutoffs is between $0.1437165$ and $0.1437168$. Six selections and 34 rejections already exceed this coefficient at cutoff $1/20$. The example tests a proposed cost estimate. A [pair of integer calculations](cutoff-envelope/review.md) also rules out extending the real-zero argument for unrestricted actions to every bounded cutoff, even at the initial state. [LaTeX](cutoff-envelope/lines.tex) · [Source archive](cutoff-envelope/arxiv.tar.gz) · [Verification](cutoff-envelope/review.md)

The [independent multiplier comparison](independent-multipliers/split.pdf) gives an exact convex order test and a transfer to every shorter law even when this test fails. It determines the optimal leading cost with and without exact layer coverage as both budgets grow. The [Lean proof](independent-multipliers/anc/Check.lean) covers the continuous profile transfer at the two infima and an exact two-choice obstruction to a second-moment test. [LaTeX](independent-multipliers/split.tex) · [Source archive](independent-multipliers/arxiv.tar.gz) · [Verification](independent-multipliers/review.md)

The [cutoff comparison](cutoff-constraints/gate.pdf) keeps both budgets. Even the true cutoff can be insufficient for the deletion estimate. At $k=2$, $M=2^{512}$ the relaxed cost exceeds $1/2$ and the loss $C$ is less than $1/2$. The adjacent infima still decrease. As both budgets grow, a single quadratic constraint gives the sharp normalized cost $\sqrt{7/(108\pi)}$ for that relaxation. The fully calibrated cost has a strictly smaller leading coefficient. The [Lean application](cutoff-constraints/anc/Check.lean) proves the finite Poisson upper bound on the relaxation. [LaTeX](cutoff-constraints/gate.tex) · [Source archive](cutoff-constraints/arxiv.tar.gz) · [Verification](cutoff-constraints/review.md)

The [deletion cost paper](deletion-polynomials/coins.pdf) determines the supremum $Z_M$ for a deletion with $M=N-k$ rejections and arbitrary finite selection budgets. For $M\ge2$,

$$
Z_M < \sqrt{\frac{7M}{108\pi}}\left(1-\frac{\max\{0.3,0.69-0.073\sqrt M\}}{M}\right).
$$

The leading coefficient is sharp. The normalized adjacent decrease $M(N-1)(v_{k,N-1}-v_{k,N})/D$ exceeds $0.00124$ if $k\ge9M$ and $0.002$ if $k\ge10M$. For $M\ge13$ and $k\ge8M$ with either $M\ge57$ or $k\ge8M+640$, a [separate finite argument in Lean](deletion-polynomials/anc/Check.lean) proves that the normalized decrease exceeds $1/4000$. [LaTeX](deletion-polynomials/coins.tex) · [Archive](deletion-polynomials/arxiv.tar.gz) · [Reproduction](deletion-polynomials/) · [Verification](deletion-polynomials/review.md)

The [sharp one-step asymptotic](sharp-differences/point.pdf) determines the leading constant for an individual adjacent decrease. For any sequence with $\min(k,N-k)\to\infty$,

$$
\frac{(N-k)(N-1)}{D}(v_{k,N-1}-v_{k,N})\longrightarrow\frac{\kappa}{2}.
$$

The same constant controls differences over arbitrary intervals through Corollary 1.2. The proof compares the two finite optimizer tables and uses the strict spreading of the limiting price quantiles. [LaTeX](sharp-differences/point.tex) · [Source archive](sharp-differences/arxiv.tar.gz) · [Checks](sharp-differences/) · [Formal scope](sharp-differences/review.md)

The [extremal laws paper](reward-profiles/profiles.pdf) describes exactly which sequences attain the leading loss as $D\to\infty$. When at most $s$ distinct values are allowed, the limiting scaled loss $\kappa_s$ increases strictly from $s=2$ onward, with $\kappa_3=0.132447139880686\ldots$ and $\kappa-\kappa_s\sim K/s^2$ for an explicit $K>0$. The paper includes [exact three-value tests](reward-profiles/verified/three.txt). [LaTeX](reward-profiles/profiles.tex) · [Source archive](reward-profiles/arxiv.tar.gz) · [Reproduction](reward-profiles/) · [Scope and verification](reward-profiles/review.md)

For **individual laws**, matching the expected top-$k$ sum and imposing an affine upper bound on the integrated quantile can force every output to have a strictly larger ratio. The [paper](individual-laws/transport.pdf) proves this for every pair $1\le k<n<N$, including a three-point output. The [Lean proof](monotonicity/lean/Prophet58/EnvelopeComplete.lean) establishes the obstruction for arbitrarily small perturbations. The paper also locates a sign transition for a second transformation when $n-k$ is of order $\sqrt{n\log n}$. These tests explain why replacing the calibrated policy comparison by a prescribed map on laws can fail. [LaTeX](individual-laws/transport.tex) · [Source archive](individual-laws/arxiv.tar.gz) · [Reproduction](individual-laws/) · [Verification](individual-laws/review.md)

A [classification of layer matching](layer-matching/layers.pdf) rules out a pointwise shortcut at every adjacent pair with $T>k$. Changing each tail probability to preserve the prophet count gives a universal comparison only from capacity or, for one choice, at multiples of the shorter horizon. For each capacity a single three-point law also has an increasing ratio at every step above capacity. These are comparisons of prescribed laws. [LaTeX](layer-matching/layers.tex) · [Source archive](layer-matching/arxiv.tar.gz) · [Certificates](layer-matching/) · [Lean proof for pairs of laws](layer-matching/formal/) · [Verification](layer-matching/review.md)

The [companion paper](threshold-duality/duality.pdf) proves exact finite duality for the threshold-density program and constructs a randomized quantile rule attaining the same fraction of the prophet on every layer. Its label assignment supplies a second proof of the policy lemma used for the horizon comparison. [Source and checks](threshold-duality/) · [Submission archive](threshold-duality/arxiv.tar.gz)

For **two choices**, the [adjacent differences paper](adjacent-differences/differences.pdf) proves

$$
\lim_{n\to\infty}n(n+1)(v_{2,n}-v_{2,n+1})=\frac{1-\beta_2}{P_2}\in(0.269,0.276),
\qquad 0.8371400888\le\beta_2<0.8371400896.
$$

Here $P_2$ is the limiting prophet reward per observation at compact optimizers of mean one. The normalized differences have a strict local maximum at 6 and a strict local minimum at 8. The [Lean application](adjacent-differences/anc/Check.lean) proves these finite inequalities directly for separate infima over laws. [LaTeX](adjacent-differences/differences.tex) · [Source archive](adjacent-differences/arxiv.tar.gz) · [Reproduction](adjacent-differences/) · [Scope and verification](adjacent-differences/review.md)

For **two selections at every horizon**, [a separate proof](two-choice-kernel/two.pdf) gives a strict drop greater than $1/(500T(T-1))$ and a gap above $\beta_2$ greater than $1/(500(T-1))$. The [Lean theorem](monotonicity/lean/Prophet58/PairComplete.lean) covers the original infima, the finite certificates and the infinite range. [LaTeX](two-choice-kernel/two.tex) · [Standalone source package](two-choice-kernel/arxiv.tar.gz) · [Reproduction](two-choice-kernel/) · [Verification](two-choice-kernel/review.md)

For **one selection at every horizon**, [a scalar argument](one-choice-kernel/one.pdf) gives $v_{1,T}-v_{1,T+1}>1/(100T^2)$ and $v_{1,T}>\beta_1+1/(100T)$. [Lean](monotonicity/lean/Prophet58/MeshComplete.lean) verifies both bounds. The paper also proves that the scaled drop tends to a constant in $(0.243548,0.243549)$ by deriving a second-order expansion. [LaTeX](one-choice-kernel/one.tex) · [Standalone source package](one-choice-kernel/arxiv.tar.gz) · [Reproduction](one-choice-kernel/) · [Verification](one-choice-kernel/review.md)

For **four selections at every horizon**, the [terminal credit argument](four-choice-kernel/four.pdf) gives $v_{4,T}-v_{4,T+1}>1/(50T(T-3))$. Through $T=118$ the coefficient increases to $1/16$. A credit for each unfilled slot at the forced boundary gives one bound for every longer horizon of at least 120 observations. The [Lean proof](monotonicity/lean/Prophet58/QuartComplete.lean) includes the smaller horizons and a lower bound above the limit. [LaTeX](four-choice-kernel/four.tex) · [Standalone archive](four-choice-kernel/arxiv.tar.gz) · [Reproduction](four-choice-kernel/) · [Verification](four-choice-kernel/review.md)

For **three selections at every horizon**, the [bilinear comparison](three-choice-kernel/three.pdf) gives $v_{3,T}-v_{3,T+1}>1/(100T(T-2))$. Through $T=214$ the scaled drop exceeds $1/8$. The [Lean proof](monotonicity/lean/Prophet58/TrioComplete.lean) includes both estimates and the strict gap above $\beta_3$. [LaTeX](three-choice-kernel/three.tex) · [Standalone source package](three-choice-kernel/arxiv.tar.gz) · [Reproduction](three-choice-kernel/) · [Verification](three-choice-kernel/review.md)

For **$k(T+1-k)\ge2500(T+1)$**, a [Gaussian comparison](gaussian-comparison/heat.pdf) proves $MT(v_{k,T}-v_{k,T+1})>0.0069D-0.32\ge D/2000$, where $M=T+1-k$ and $D^2=kM/(T+1)$. The [Lean proof](monotonicity/lean/Prophet58/HeatComplete.lean) covers this inequality and the summed bound with its harmonic correction. This applies whenever both budgets reach 5,000 and also for unequal budgets such as $k=2501$, $M=6252500$. [LaTeX](gaussian-comparison/heat.tex) · [Standalone archive](gaussian-comparison/arxiv.tar.gz) · [Reproduction](gaussian-comparison/) · [Verification](gaussian-comparison/review.md)

For **large selection and rejection budgets**, put $M=T+1-k$ and $D=\sqrt{kM/(T+1)}$. If $D\ge10^4$, then $MT(v_{k,T}-v_{k,T+1})/D>0.0071-14.6/D>1/200$. The [proof](large-budgets/bulk.pdf) and [Lean theorem](monotonicity/lean/Prophet58/BulkComplete.lean) give a quantitative correction above the limiting ratio. A separate asymptotic argument gives a lower limit greater than $0.0115$ for the scaled drop. [LaTeX](large-budgets/bulk.tex) · [Submission archive](large-budgets/arxiv.tar.gz) · [Reproduction](large-budgets/) · [Verification](large-budgets/review.md)

For **the first twelve increments at every capacity**, the [affine bound](affine-bounds/affine.pdf) improves the coefficient to $1/400$. The [Lean proof](monotonicity/lean/Prophet58/AffineComplete.lean) includes all 93 grids and the summed comparison between any two horizons from $k$ through $k+12$. [LaTeX](affine-bounds/affine.tex) · [Standalone archive](affine-bounds/arxiv.tar.gz) · [Reproduction](affine-bounds/) · [Verification](affine-bounds/review.md)

The [first three increments](early-steps/early.pdf) have a separate proof with explicit constants. For shorter horizons $k$, $k+1$ and $k+2$ the respective drops are at least $3/(512(k+1))$, greater than $3/(2800(k+1))$ and greater than $1/(1500(k+2))$. The [Lean theorem](monotonicity/lean/Prophet58/Early.lean) proves all three together for every $k\ge1$ without the general numerical estimates. [Source and checks](early-steps/) · [Review](early-steps/review.md) · [Submission archive](early-steps/arxiv.tar.gz)

</details>

<details>
<summary>Historical estimates, proof packages and exploration notes</summary>

Write $v_{k,T}=\mathrm{val}(k,T)$, $N=T+1$, $M=N-k$ and $D=\sqrt{kM/N}$ for adjacent horizons. The first two rows cover all cases. The earlier finite-reduction bound in the third row assumes $k\ge5$ and $M\ge2$.

| Capacity and horizon | Comparison | Evidence |
| --- | --- | --- |
| Every $1\le k<N$ | $v_{k,N-1}-v_{k,N}>23D/(20000M(N-1))$ | [Preprint](stopped-moment/moment.pdf) · [Proof and certificates](stopped-moment/) · [Formal statements](stopped-moment/anc/Check.lean) · [Verification](stopped-moment/review.md) |
| Every $1\le k<N$ | $v_{k,N-1}-v_{k,N}\ge D/(1000M(N-1))$ | [Preprint](monotonicity/monotonicity.pdf) · [Proof and certificates](monotonicity/) · [LaTeX](monotonicity/monotonicity.tex) · [Submission archive](monotonicity/arxiv.tar.gz) · [Lean scope](monotonicity/lean/) |
| $N\ge160000$, $D\ge90$ or $k\ge64M$ | $v_{k,N-1}-v_{k,N}\ge D/(10000M(N-1))$ | [Preprint](finite-reduction/transfer.pdf) · [Proof and certificates](finite-reduction/) · [LaTeX](finite-reduction/transfer.tex) · [Submission archive](finite-reduction/arxiv.tar.gz) · [Lean scope](finite-reduction/lean/) |
| $N\ge T+2$ with $T$ and $N-k$ sufficiently large | $v_{k,T}-v_{k,N}\ge (\sqrt k/25000)(1/T-1/N)$ | [Preprint](horizon-expansion/comparison.pdf) · [Proof and certificates](horizon-expansion/) · [LaTeX](horizon-expansion/comparison.tex) · [Submission archive](horizon-expansion/arxiv.tar.gz) · [Lean scope](horizon-expansion/lean/) |
| $1\le M\le12$ | $v_{k,T}-v_{k,T+1}>D/(400MT)$ | [Preprint](affine-bounds/affine.pdf) · [Complete Lean proof](monotonicity/lean/Prophet58/AffineComplete.lean) · [Checks](affine-bounds/) |
| $M\ge13$, $k\ge8M$ and either $M\ge57$ or $k\ge8M+640$ | $MT(v_{k,T}-v_{k,T+1})>D/4000$ | [Preprint](deletion-polynomials/coins.pdf) · [Complete Lean proof](monotonicity/lean/Prophet58/CoinComplete.lean) · [Checks](deletion-polynomials/) |
| $D\ge50$ | $MT(v_{k,T}-v_{k,T+1})>0.0069D-0.32\ge D/2000$ | [Preprint](gaussian-comparison/heat.pdf) · [Complete Lean proof](monotonicity/lean/Prophet58/HeatComplete.lean) · [Checks](gaussian-comparison/) |
| $D\ge10^4$ | $MT(v_{k,T}-v_{k,T+1})/D>0.0071-14.6/D>1/200$ | [Preprint](large-budgets/bulk.pdf) · [Lean proof of Theorem 1.1](monotonicity/lean/Prophet58/BulkComplete.lean) · [Checks](large-budgets/) |
| Earlier estimate for two diverging budgets | $v_{k,T+1}<v_{k,T}$ with a rescaled lower limit of at least $1/200$ | [Preprint](growing-budgets/transfer.pdf) · [Proof and certificates](growing-budgets/) · [LaTeX](growing-budgets/transfer.tex) · [Submission archive](growing-budgets/arxiv.tar.gz) · [Lean scope](growing-budgets/lean/) |
| Four selections, every $T\ge4$ | $v_{4,T}-v_{4,T+1}>1/(50T(T-3))$ | [Preprint](four-choice-kernel/four.pdf) · [Complete Lean proof](monotonicity/lean/Prophet58/QuartComplete.lean) · [Checks](four-choice-kernel/) |
| Four selections, earlier bound | $v_{4,T}-v_{4,T+1}\ge1/(200(T+1)^2)$ | [Preprint](four-choice/four.pdf) · [Proof and certificates](four-choice/) · [LaTeX](four-choice/four.tex) · [Submission archive](four-choice/arxiv.tar.gz) · [Lean scope](four-choice/lean/) |
| Three selections, every $T\ge3$ | $v_{3,T}-v_{3,T+1}>1/(100T(T-2))$ | [Preprint](three-choice-kernel/three.pdf) · [Complete Lean proof](monotonicity/lean/Prophet58/TrioComplete.lean) · [Submission archive](three-choice-kernel/arxiv.tar.gz) · [Checks](three-choice-kernel/) |
| Earlier three-choice bound | $v_{3,T}-v_{3,T+1}\ge1/(200(T+1)^2)$ | [Preprint](three-choice/three.pdf) · [Proof and certificates](three-choice/) · [LaTeX](three-choice/three.tex) · [Submission archive](three-choice/arxiv.tar.gz) · [Lean scope](three-choice/lean/) |
| Two selections, every $T\ge2$ | $v_{2,T}-v_{2,T+1}>1/(500T(T-1))$ | [Preprint](two-choice-kernel/two.pdf) · [Complete Lean proof](monotonicity/lean/Prophet58/PairComplete.lean) · [Submission archive](two-choice-kernel/arxiv.tar.gz) · [Checks](two-choice-kernel/) |
| Earlier two-choice bound | $v_{2,T}-v_{2,T+1}\ge10^{-3}/(T+1)^2$ | [Preprint](two-choice/transfer.pdf) · [Proof and certificates](two-choice/) · [LaTeX](two-choice/transfer.tex) · [Submission archive](two-choice/arxiv.tar.gz) · [Lean scope](two-choice/lean/) |
| One selection, every $T\ge1$ | $v_{1,T}-v_{1,T+1}>1/(100T^2)$ | [Preprint](one-choice-kernel/one.pdf) · [Complete Lean proof](monotonicity/lean/Prophet58/MeshComplete.lean) · [Checks](one-choice-kernel/) · [Earlier balancing proof](single-unit.md) |
| Every capacity, from $k$ to $k+1$ draws | $v_{k,k+1}<v_{k,k}=1$ | [Three-atom argument](coupling/README.md#endpoint-pairs) · [Lean proof](monotonicity/lean/Prophet58/FirstDrop.lean) |
| Every capacity, from $k+1$ to $k+2$ draws | $v_{k,k+2}<v_{k,k+1}$ | [Uniform proof](early-steps/) · [Lean proof](monotonicity/lean/Prophet58/SecondDrop.lean) · [Large capacities](near-capacity/README.md) · [Finite certificates](near-capacity/finite/README.md) · [Two-choice pilot](paper.pdf) |
| Every capacity, from $k+2$ to $k+3$ draws | $v_{k,k+3}<v_{k,k+2}$ | [Uniform proof](early-steps/) · [Lean proof](monotonicity/lean/Prophet58/ThirdDrop.lean) · [Earlier replays](near-capacity/three-rejections/README.md) · [Paper](near-capacity/three-rejections/diagonal.pdf) · [Review](near-capacity/three-rejections/review.md) |
| Every capacity, from $k+3$ to $k+4$ draws | $v_{k,k+4}<v_{k,k+3}$ | [Proof, exact replays and Lean scope](near-capacity/four-rejections/README.md) |
| Every capacity, from $k+4$ to $k+5$ draws | $v_{k,k+5}<v_{k,k+4}$ | [Proof and exact replays](near-capacity/five-rejections/README.md) |
| All $1\le k\le T\le22$ | $v_{k,T+1}<v_{k,T}$ | [Complete coverage and exact replay](ordered-cuts/finite-search/horizon22/README.md) |
| Two choices, 17 to 18 draws | $v_{2,17}-v_{2,18}\ge0.0003188318$ | [Rational Bellman-potential certificate](extremal/beta-potentials/README.md) |
| Two choices, 50 to 51 draws | $v_{2,50}-v_{2,51}\ge0.0001033403$ | [Exact certificates](extremal/beta-potentials/long-range/) |
| Three choices, 45 to 46 draws | $v_{3,45}-v_{3,46}\ge0.0001393545$ | [Exact certificates and a rising individual law](extremal/beta-potentials/long-range/) |
| Two selections, from two through seven draws | $v_{2,T+1}<v_{2,T}$ for $2\le T\le6$ | [Exact word game](ordered-cuts/README.md) · [Five-to-four transfer](ordered-cuts/five-to-four/README.md) · [Rational intervals](ordered-cuts/six-and-seven/README.md) |

The [inverse-horizon expansion](horizon-expansion/) gives $v_{k,T}=\beta_k+k(1-\beta_k)/(2P_kT)+o_k(1/T)$ at each fixed capacity. Here $\beta_k$ is the limiting ratio and $P_k$ is the limiting prophet reward per draw of compact optimizers normalized to unit mean. The expansion alone leaves adjacent differences undetermined. The [finite reduction](finite-reduction/) covered every capacity from $T=159999$ onward. The [full comparison](monotonicity/) removes the horizon cutoff.

The [four-choice argument](four-choice/) tracks both possible changes of a signed extension of the skip probability. A first-order correction bounds the finite policy uniformly from 1,800 draws onward. Earlier comparisons use 1,796 integer enclosures and $v_{4,4}=1$. The limiting infimum is at least $0.89454$. An [exact example](four-choice/odds.py) rules out a transfer relying on dilation of tail odds with fixed layer means, even after optimizing the dilation.

The [three-choice argument](three-choice/) controls the cost of removing a rejection with a bound that works at every step size up to $1/9000$. Its finite calculation uses 8,997 integer enclosures, with $v_{3,3}=1$ separately. For $r_\infty=\inf_{n\ge3} v_{3,n}$ it gives $v_{3,n}-r_\infty\ge1/(200(n+1))$ and $r_\infty\ge0.87392$.

The [growing-budget proof](growing-budgets/) removes one rejection by changing the quantile rule and tracking the probability that the virtual rejection is still needed. It uses the joint history at the shared separator. The earlier tests below concern other deletion rules.

Deleting a rejection from the longer optimal policy gives the required shorter coverage outside an [explicit interval of quantiles](extremal/beta-potentials/deletion-window.md). [Exact joint bounds](ordered-cuts/deletion-coupling/uniform/README.md) show that uniform deletion fails inside that interval for every optimal two-selection flow at longer horizons 8 through 11. An [exact joint test](horizon-expansion/deletion.py) rules out uniform deletion for every optimal full-coverage three-choice flow at 100 draws. A [single choice of rank weights](ordered-cuts/rank-repair/family/README.md) repairs all four transfers for every optimal longer flow. For fixed capacity at least two and sufficiently large horizons, [only a bounded interval of scaled layers remains](extremal/beta-potentials/deletion-compact-window.md) for uniform deletion. The [scalar deletion test](extremal/beta-potentials/deletion-compact-window.md#exact-finite-shape-of-the-scalar-test) has one finite transition at each sufficiently large horizon for fixed capacity at least two. Giving the second rejection weight $3/2$ and the rest weight one yields a gain of at least $1/2500$ throughout. At two choices and longer horizons 9 through 11, [word-dependent deletion couples every pair of optimal flows](ordered-cuts/deletion-coupling/two-choice/README.md), while independent deletion ranks cannot realize an optimal pair. For the canonical Markov words, the rank can be chosen as decisions arrive at horizons 9 and 10; at 11 exact coupling requires access to future actions. Preserving even one exact Bernoulli layer [forces last-rejection deletion on every input word](ordered-cuts/deletion-coupling/single-layer-rigidity.md), which fails on the robust nine-draw optimum. A [coupling criterion](ordered-cuts/deletion-coupling/README.md) permits the deletion to depend on the word.

In the calibrated dual, splitting by the final decision [requires coupling along at most one comparator path](ordered-cuts/branch-separator.md) at every horizon. For fixed capacity the [conditional logarithmic reward law and separator crossings](extremal/mean-separator.md) locate the turns of this path. For two selections from eight to nine draws, [one shared cell is necessary and sufficient](ordered-cuts/root-split-obstruction/README.md) for a proof by this induction. Section 2 of the [full proof](monotonicity/monotonicity.pdf) combines both continuations at the shared cell, retaining the deletion probability conditional on the entire history. The [rational check](monotonicity/audit/cell.py) exhibits two distinct corrections at the same state. A [four-value example](static-option/review.md#the-shared-decision) shows how a single coefficient cancels the opposite errors of two branches in the word dual.

A [change to the highest body atom](extremal/atom-transfer/README.md) gives an explicit positive margin in the adjacent comparison. The [best extension preserving the short Bellman calls](extremal/atom-transfer/fixed-calls.md) requires only $k$ additional real variables.

[Sharp stability bounds](extremal/beta-potentials/stability.md) control the next-horizon ratio of every near-minimizing law and give exact order $s^{1+1/k}$ for the mixed-horizon deviation from its tangent. For $k>1$, the [leading coefficient and optimal tail shape](extremal/beta-potentials/leading-term.md) are explicit.

[Deleting one draw at the longer optimizer](extremal/beta-potentials/reverse-endpoint/README.md) strictly raises its ratio for every $N>k$. An announced mixture of the adjacent horizons has positive derivative at the longer endpoint. The [full comparison](monotonicity/) also orders the two deterministic endpoints after optimizing each separately.

Every [normalized minimizing sequence](extremal/uniqueness.md) converges to the same body and escaped mean. Its limiting ratio at the next horizon is strictly smaller for [one rejection through 100 short draws](one-rejection/transfer/README.md). [Independent review](extremal/uniqueness-review.md)

A [uniform finite-horizon bound](near-capacity/growing-rejections.md) guarantees at least a constant times $\sqrt R$ strict decreases among the first $R\le k$ steps. Infinitely many fixed rejection counts also give strict decrease for every sufficiently large capacity.

The [thinning theorem](thinning.md) gave an early bound on a possible increase. The [finite search](ordered-cuts/finite-search/README.md) includes a separate proof of the ten-choice step from 30 to 31 draws. [Earlier research note](adjacent-horizons.pdf) · [LaTeX](adjacent-horizons.tex) · [Verification of that note](adjacent-review.md)

For every fixed capacity, the [largest atom of the compact optimizer](extremal/top-frequency.md) has probability of order $N^{-2}$. The [successive upper levels](extremal/upper-band.md) have an explicit relative cumulative profile. The [optimal move of this atom](extremal/atom-transfer/optimal-top-move.md) leaves a fraction of order $1/N$ in place and reduces the adjacent trial slack by order $N^{-(k+1)}$.

The [nearby-horizon estimate](extremal/nearby-horizons.md) bounds the error from using one horizon’s optimizer at another and the negative part of its centered trial-slack curvature.

The [shorter prophet envelope](extremal/compaction/previous-horizon.md) quantifies the gain from removing the call constraints lost on deleting one draw. The [fixed-call correction bound](extremal/atom-transfer/extension-scale.md) quantifies the best adjacent improvement from every modification preserving the shorter Bellman calls in terms of the new prices and their distances to the old thresholds.

The [exact quantile oracle](quantile-oracle/README.md) checks a rational policy on the whole unit interval and gives a polynomial bit-time approximation theorem. For one selection, [one rejection deletion couples the optimal decision times](ordered-cuts/deletion-coupling/single-choice/README.md) at every pair of horizons. At every fixed capacity, [uniform deletion attains the longer target](extremal/beta-potentials/deletion-positive-layer.md) above the positive-body frequency and a small interval below it for sufficiently large horizons. The [terminal run calculation](ordered-cuts/deletion-coupling/terminal-run.md) rules out exact transfer to a shorter optimum by uniform deletion at all sufficiently large fixed capacities and horizons.

[Random block comparison and variation bounds](thinning-variation/README.md) give $|v_{k,n+1}-v_{k,n}|=O_k(n^{-2})$ at fixed capacity. Across all horizons the total variation is of order $k^{-1/2}$. The adjacent theorem now shows that the total variation equals $1-\beta_k$.


The [companion paper](ordered-cuts/word-game.pdf) gives an exact rectangular recursion and dual for all capacities. Its [review and replay record](ordered-cuts/review.md) distinguishes the certified finite decreases from an obstruction to one projection method. [LaTeX source](ordered-cuts/word-game.tex)

The [one-rejection decision recurrence](one-rejection/recurrence.md) uses one scalar per time step. A separate [one-rejection characterization and rational certificate](one-rejection/README.md) places $v_{2,3}$ in $[0.9336531698,0.9336531699)$. A [compact finite-dimensional adversary](compact.md) gives an exact real-algebraic decision procedure for each specified pair. [Coupling obstructions](coupling/README.md) explain why optimizing independent thinning or matching prophet layers on individual laws falls short.

For every $k<T$, the [extremal-law analysis](extremal/README.md) shows that the infimum is unattained by ordinary laws. In the compact model, every optimizer has a positive escaped mean and the same mass at zero. The [one-choice result](extremal/single-unit-transfer/README.md) proves that each short-horizon compact optimizer itself has a strictly smaller ratio at the next horizon. For two choices the [fixed-law proof](nearby-law/nearby.pdf) gives a strict decrease at the next five horizons for every sufficiently large starting horizon. A finite-horizon criterion for the same optimizer appears in the [increment identity](extremal/increment.md). [Verification](extremal/review.md)

For fixed $r$ forced rejections, the [normalized worst-case regret](near-capacity/fixed-rejections.md) converges to the sharp additive regret of a bounded Poisson selection problem. The [finite error bound](near-capacity/fixed-rejections.md#a-logarithmic-first-moment-bound-for-near-maximizers) is of order $(1+\log N)/N$ for fixed $r$. Strict separation of the two- and three-rejection constants, followed by finite certificates, proves the third adjacent step at every capacity. A separate [support-size bound](extremal/support-size.md) shows that an ordinary-law sequence approaching the optimum at $k<T$ must allow at least $T+1$ atoms if its laws have finite support. [Rare-mean retuning](extremal/retuning.md) alone can fail on a fixed body.

For fixed capacity the [positive body frequency](extremal/positive-frequency.md) eventually decreases at every horizon. The [two-sided finite-to-limit estimate](extremal/finite-limit-error.md) bounds the absolute error by $O_k(1/T)$. Neither estimate settles every adjacent sign. [Review and replay](ordered-cuts/finite-search/review.md)

For the corrected general comparison, use the [current proof package](horizon-comparison/arxiv.tar.gz) and [verification record](horizon-comparison/review.md).

</details>

## Earlier two-choice pilot

**Pilot result, 2 December 2026.** For the optimal adaptive online reward relative to the expected sum of the two largest i.i.d. draws, the worst-case ratio falls strictly between horizons three and four.

$$\mathrm{val}(2,4)<0.908156<0.9328\le\mathrm{val}(2,3).$$

The right endpoint applies to every admissible law. The left endpoint comes from optimizing over every admissible policy on an explicit five-atom law. The values at either horizon need not equal these certificates. The [exact duality paper](threshold-duality/) later enclosed $v_{2,3}$ in an interval of width $10^{-26}$.

[Two-page paper](paper.pdf) · [LaTeX source](paper.tex) · [Exact finite characterization and single-unit baseline](characterization.md) · [Status audit](status.md) · [Review and replay](review.md) · [Pilot ceiling](PILOT.md)

The [three-draw proof](lower.md) uses a single quantile policy simultaneously across all reward levels. The [four-draw proof](upper.md) evaluates optimal Bellman decisions and the exact prophet benchmark. For fixed $r$ forced rejections, the [normalized worst-case regret](near-capacity/fixed-rejections.md) converges to the sharp additive regret of a bounded Poisson selection problem. Strict separation of the two- and three-rejection constants, followed by finite certificates, proves the third adjacent step at every capacity. A separate [support-size bound](extremal/support-size.md) shows that an ordinary-law sequence approaching the optimum at $k<T$ must allow at least $T+1$ atoms if its laws have finite support. [Rare-mean retuning](extremal/retuning.md) alone can fail on a fixed body.

The pilot was an internal calculation. The [later review of the two-choice theorem](two-choice-kernel/) has a different scope from the general result.

The [calibrated branch extension](ordered-cuts/root-extension.md) gives an exact cost formula and a quantitative obstruction to retaining a near-optimal shorter witness.
