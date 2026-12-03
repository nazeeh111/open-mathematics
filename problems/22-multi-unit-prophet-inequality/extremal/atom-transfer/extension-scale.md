# How much can a fixed-call extension improve the adjacent comparison?

Fix $k$, $N=n+1$ and $r=\operatorname{val}(k,n)$. Normalize the compact short optimizer to mean one and write $G$ for its call. Hold fixed the values of $G$ at every old reachable threshold, including zero. Write $B^*$ for the largest possible reduction of the longer trial slack $D_{N,k}-rP_{N,k}$ in this family. In particular $B^*$ compares to the original short law evaluated at the longer horizon. The admissible extensions and their exact finite optimization are described in the [fixed-call formula](fixed-calls.md).

On the new all-selection path, let $\theta_j=d_{n-k+j,j}$ be the original decision price with $j$ slots remaining. For $2\le j\le k$, let $\delta_j$ be the distance from $\theta_j$ to the nearest old threshold. For all sufficiently large $n$,
$$
 B^*=\Theta_k\!\left(n^{-(k+1)}+
             \sum_{j=2}^k \delta_j n^{-2-2(k-j)}\right).
$$
The bounds are uniform even if a new price coincides with an old node or approaches one very closely. For example, for $k=2$ the expression is $n^{-3}+\delta_2 n^{-2}$. Thus the distance of the new initial price from the old grid determines whether this family can offer more than the [highest-atom move](optimal-top-move.md) alone.

**Local scales.** Denote the old all-selection thresholds by $y_j=d_{n-k+j-1,j}$. For $j\ge2$ one has $y_j\le\theta_j\le y_j+1$. These heights are bounded below by a positive multiple of $n$ and separated from the other corner heights and the maximum by positive multiples of $n$. The one-slot prices have spacing at most one. Hence each new price strictly between old nodes belongs to a gap $(a,b)$ of width at most one, and the gaps for different $j\ge2$ are disjoint. Throughout a fixed-size neighborhood of $\theta_j$ both quantile endpoints are between $c_k/n$ and $C_k/n$. For the lower bound use survival strictly above $y_j+b_kn$; the upper bound follows from stationarity at macroscopic heights. Every atom here has mass at most $C_k/n^2$. These facts follow from the [upper-band estimates](../upper-band.md).

Both endpoints of the gap containing $\theta_j$ have mass at least $c_k n^{-2-(k-j)}$. Indeed any endpoint at this height in row $j$ must equal $y_j$, since $a\ge y_j$. It is then visited with probability at least $c_kn^{-(k-j)}$ on the all-selection prefix. No row with more slots occurs at this height. For a row with fewer slots its initial threshold exceeds the endpoint by order $n$. Since time increments are at most one, its state is reached after at least a fixed positive fraction of the draws. It also has at least a fixed positive fraction still to come, since the threshold cannot exceed the remaining horizon. In an initial interval shorter than the elapsed fraction one can reach the required slot count with constant probability by selecting once in each of a fixed number of blocks. The selection rates for rows with at least two slots in those blocks are bounded below by $c_k/n$; all rates are bounded above by $C_k/n$. Then reject until the stated location, with probability bounded below because the remaining horizon is still macroscopic. This proves the visitation lower bound for at least one cell at each endpoint. Its allocated beta mass is its visit probability divided by $rn$. Since the beta density is $O_k(n)$, this implies the claimed lower bound on atom probability.

**Upper estimate.** For an admissible replacement call $H$, put $v_j=G(\theta_j)-H(\theta_j)\ge0$ for $j\ge2$. It is zero on an old node. The online decrement $u_1$ at the new one-slot cell is at most $cm$, where $m=\Theta_k(n^{-2})$ is the top atom: the old last chord gives slope $-m$ as a lower bound for the slope of $H$ to the right of the maximum. For $j\ge2$ the [exact recursion](fixed-calls.md) gives
$$
 u_j=v_j+H(\theta_j)-H(\theta_j+u_{j-1})\le v_j+C_k u_{j-1}/n.
$$
The last bound uses the mean-one Markov bound for the replacement body above $\theta_j$. Iterating gives $u_k\le C_k(n^{-(k+1)}+\sum n^{-(k-j)}v_j)$.

Let $s$ be the old survival on $(a,b)$, $l=\theta_j-a$, $h=b-\theta_j$, and $B=B_{N,k}$. Average replacement survivals on the two parts are $s+v_j/l$ and $s-v_j/h$, since differences of call values integrate survival. Convexity of $H$ and its unchanged values at consecutive old nodes bound these averages between the old chord slopes in survival units just outside $(a,b)$. Thus both stay between $c_k/n$ and $C_k/n$: the changes from $s$ are at most the endpoint atom masses. Throughout this range
$$
 -B''(p)=N(N-1)\Pr(\operatorname{Bin}(N-2,p)=k-1)=\Theta_k(n^2).
$$
By Jensen in the two subintervals and cancellation of the linear terms, prophet loss in the gap is at least $c_k n^2 v_j^2(1/l+1/h)$. Every other old gap has nonnegative loss by Jensen, and beyond the maximum the loss is nonnegative by $B(p)\le Np$, accounting for escaped mean. Subtracting $r$ times the summed losses from the online decrement and maximizing each resulting quadratic separately proves the upper estimate, since $(1/l+1/h)^{-1}$ is comparable to $\delta_j=\min(l,h)$.

**Lower estimate.** Fix any $j\ge2$ with $\delta_j>0$. Leave the old call unchanged except in its gap, inserting a node at $\theta_j$ with ordinate lowered by $v=\eta\delta_j n^{-2-(k-j)}$, and interpolate linearly. For fixed sufficiently small $\eta>0$ the endpoint mass bounds ensure both new slopes respect convexity and the survival range. The new law has the same escaped mean and unchanged short Bellman data. At rows below $j$ the online decrement is zero, at row $j$ it is $v$, and at each subsequent row it is at least $c_k/n$ times the preceding decrement. Indeed those integration intervals have length at most $v$, are separated from the modified gap, and the old survival there is at least $c_k/n$. The actual prophet loss is at most $C_k n^2 v^2/\delta_j$ by the opposite curvature bound on the two constant survival pieces. Hence the slack gain is at least $c'_k\delta_j n^{-2-2(k-j)}$ by choosing $\eta$ small. The highest-atom move separately supplies a gain of order $n^{-(k+1)}$. Taking the largest of these at most $k$ separate gains proves the lower bound on their sum up to a $k$-dependent constant.

This criterion bounds corrections with the old calls held fixed. Comparing it with the unrestricted residual $D_{N,k}-rP_{N,k}$ at the short optimizer is still necessary to infer the general adjacent sign by this route.

For the isolated root modification one can also test the gain exactly. With $j=k$ and the above gap notation, let $m_a,m_b$ be the endpoint atom probabilities. The permitted depths are $0\le v\le\min(lm_a,hm_b)$, and the gain is
$$
 v-r[(l+h)B(s)-lB(s+v/l)-hB(s-v/h)].
$$
Its derivative is $1-r[B'(s-v/h)-B'(s+v/l)]$, decreasing strictly on the interior and equal to one at zero. Thus the optimal depth is the upper endpoint if the derivative is nonnegative there, and otherwise the unique interior zero. This formula applies when the gap is disjoint from the other new prices, as guaranteed here for sufficiently large horizons. The [exact finite fixture](two-slot.py) checks the analogous interior modification after an initial tail adjustment.
