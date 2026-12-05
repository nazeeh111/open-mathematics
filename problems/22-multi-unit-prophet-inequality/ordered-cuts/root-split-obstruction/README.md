# A dual induction that fails from eight to nine draws

At capacity two, every nine-draw dual obtained by joining separately calibrated eight-draw rejection and selection branches has objective at least $0.8716$. The unrestricted eight-draw ratio is strictly below $0.8711$. Consequently even a choice of both branch laws, both layer marginals and the mixing masses cannot prove this adjacent comparison by the [calibrated root extension](../root-extension.md). The adjacent comparison itself is strict by the [finite-horizon certificates](../finite-search/horizon22/README.md).

Use the [calibrated dual](../calibrated-dual.md). Each sampled path has two selections and seven rejections, with a common layer $q$ for its whole path. Write $I_{a,b}$ for the indicator that the path visits a vertex with $a,b>0$, and $E_{a,b},Z_{a,b}$ for indicators of entering the vertex by selection or rejection. Let $e$ be the final edge, with $e=1$ for selection and $e=0$ for rejection. Denote the root vertex of the backward traversal by $s_*=(2,7)$. Its calibration equation is $\mathbb E(E_{s_*}-q I_{s_*})=0$. At earlier vertices, separate calibration requires
$$
 \mathbb E[\mathbf 1_{e=i}(E_{a,b}-q I_{a,b})]=0,\qquad i=0,1.
$$
These equations allow arbitrary dependence of $e$ on the layer and the path. They are homogeneous in the joint measure, so they also cover branch measures given arbitrary weights, including a zero weight. The ordinary dual imposes their sum at each cell.

## Rational lower bound on every such extension

The nine-draw objective is $\mathbb E C/\mathbb E B$, where $C=2q+q\sum_{a,b}Z_{a,b}$ and $B=B_{9,2}(q)=\mathbb E\min(2,\operatorname{Bin}(9,q))$. Require $\mathbb E B>0$. To form the certificate add the following signed linear combination of calibration errors to $C$:
$$
 L=C+x_*(E_{s_*}-q I_{s_*})
       +\sum_{s\ne s_*}x_{e,s}(E_s-q I_s).
$$
All multipliers are given as exact integers in millionths. The endpoint has $10^6 x_*=511834$. In each row the successive entries correspond to $b=1,2,\ldots$ up to the last reachable column outside the endpoint.

| Final edge $e$ | Selections $a$ | $10^6 x_{e,(a,b)}$ |
|---|---:|---|
| Rejection | 1 | 146317, 303601, 455451, 610071, 732433, 822937 |
| Rejection | 2 | 2619, 14487, 41963, 91365, 163809, 329121 |
| Selection | 1 | 235470, 451292, 629849, 764381, 857461, 917216, 953328 |

For each of the 36 possible words the resulting $L$ is affine in $q$. The [exact checker](verify.py) proves $L-0.8716 B\ge0$ for every $q\in[0,1]$ by checking the two endpoints and using Sturm's theorem on the rational polynomial as in the [ordered-cut separator](../separation.py). Convexity follows from concavity of the capped-binomial benchmark. Under separate calibration, $\mathbb E L=\mathbb E C$, which proves the stated lower bound. For the unrestricted eight-draw upper bound the checker evaluates the [archived eight-draw feasible potential](../deletion-coupling/uniform/certificates.json) in the [exact variational formula](../../extremal/beta-potentials/README.md). A feasible potential gives an upper bound on the original infimum via the reciprocal objective. The resulting rational upper bound is strictly below $0.8711$.

## Necessary cancellation in an unrestricted dual

For any ordinarily calibrated nine-draw witness let $d_b=\mathbb E[\mathbf 1_{e=1}(E_{1,b}-q I_{1,b})]$ for $1\le b\le6$. These are exactly the cells shared by the two branches. The rejection-branch error there is $-d_b$. At cells exclusive to one branch the ordinary equation already cancels its multiplier. Thus
$$
 \mathbb E L-\mathbb E C=\sum_{b=1}^6(x_{1,(1,b)}-x_{0,(1,b)})d_b.
$$
All six coefficients are positive, and their sum is $784859/10^6$. If the long objective is no larger than $\operatorname{val}(2,8)$, the right side exceeds $0.0005\mathbb E B$. In particular at least one shared cell has $d_b>\mathbb E B/1600$. Such a dual requires a selection-branch excess at that cell and the opposite excess in the rejection branch. This identifies a specific dependence that any calibrated-adversary induction achieving the adjacent comparison at this pair must preserve.

Run `python3 verify.py` in this directory. The replay uses the Python standard library. The multipliers were found numerically by allowing different rectangle entries on the two final branches, maximizing the smallest normalized payoff on finitely many layers and rounding to six decimal places. The proof uses only the rational numbers displayed above.

## Any one of the six shared cells suffices at this pair

Fix any $b_0\in\{1,\ldots,6\}$. Keep the two branch equations separate at every shared cell other than $(1,b_0)$, and impose ordinary calibration at $(1,b_0)$. There is a positive finite dual of this form whose nine-draw ratio is strictly below the lower bound $0.87109$ on the unrestricted eight-draw value. Together with the preceding lower bound, this identifies the minimum number of shared cells where cancellation must be allowed as exactly one. Each possible cell works in its own witness.

| Shared column $b_0$ | Support size | Upper bound on nine-draw objective |
|---:|---:|---:|
| 1 | 20 | 0.8707475986 |
| 2 | 19 | 0.8698507615 |
| 3 | 18 | 0.8690002348 |
| 4 | 17 | 0.8684268728 |
| 5 | 20 | 0.8681456035 |
| 6 | 20 | 0.8690234176 |

Each [archived support](one-cell-supports.json) lists the nine-bit word and $10000q$ for each atom. To recover its weights, form the linear system with a column for each atom. In a row for vertex $s$ and branch $e$, put $E_s-qI_s$ if the word ends in that branch, and zero otherwise. At the endpoint and the shared cell use one row across both branches. Give these equations right side zero and add the row $B_{9,2}(q)$ with right side one. Exact rational elimination gives positive weights and the checker substitutes them into every original equation. Vertices absent from all the listed words have both flows zero. The total measure need not equal one, since dividing by its total mass gives the same calibrated probability law and objective ratio. The nine-draw numerator is then the weighted sum of $q(2+\sum_s Z_s)$. Since the benchmark has been normalized to one, this is its objective. Every such law is a feasible unrestricted dual: summing separate equations on the two branches gives ordinary calibration.

Run `python3 one-cell.py` to check all six witnesses and the variational lower bound at eight draws. The supports were discovered by solving linear programs on $q\in\{1/10000\}\cup\{j/200:1\le j\le200\}$. Exact calibration, positivity and the comparison use only the archived atoms and their reconstructed rational weights.
