# A beta allocation at the random live decision

Fix $n=k+m$ with $k,m\ge1$, and let $\nu$ be the $\operatorname{Beta}(k,m)$ probability measure. Start at cell $(k,m)$. At an interior cell $(j,b)$ select with some probability $t_s$ and move to $(j-1,b)$, or reject and move to $(j,b-1)$. After reaching $b=0$ select all remaining draws; after reaching $j=0$ the process is exhausted. Write $x_s$ for the interior visiting probabilities and $y_s=x_s t_s$. Let $f$ be the expected number of forced selections, and let $L=f+\sum_s x_s$ be the expected position of the last selection.

The exact value $\operatorname{val}(k,n)$ is the **maximum of $L/n$** over such flows admitting the following allocation. Distribute $L\nu$ over the interior cells and one forced label. Cell $s$ must receive mass $x_s$ and first moment $y_s$. The forced label receives mass $f$. Its required first moment is
$$
 b_f=f-k+kL/n,
$$
because $\sum_s y_s=k-f$ and the beta mean is $k/n$. For a feasible allocation $f>0$: otherwise moment balance forces $L=n$, although selecting the last item on draw $n$ requires visiting the forced boundary. The virtual mean $b_f/f$ of the forced label may differ from the actual forced acceptance probability one.

## Proof by finite-dimensional duality

Use the [unrestricted potential program](README.md). At each beta coordinate $p$, assign weights summing to one to its affine rows (one per interior cell, and the constant $\mu$ row). For an assignment let $M_s,A_s$ be its cell masses and first moments, and $M_f$ the mass on the constant row. Its averaged linear functional bounds the integral of the minimum above. The coefficient on each interior potential is the mass at that cell minus its incoming mass. A parent contributes $M_s-A_s$ to its rejection successor and $A_s$ to its selection successor. The root has no parent. The coefficient on $\mu$ is $M_f-\sum_{j=1}^k j(M_{j,1}-A_{j,1})$, because reaching $b=0$ with $j$ remaining slots leads to $j$ forced selections.

At the maximizing potential there exists an assignment using only minimizing rows almost everywhere and with coefficient zero on every free coordinate. Here is a finite-dimensional justification. The coefficient vectors of such assignments form a compact convex set. Indeed the finitely many affine rows divide $[0,1]$ into finitely many intervals with a constant set of active rows on each open interval. On each such interval the possible mass and moment arrays for its active rows form the compact convex allocation set described below; interval endpoints have zero measure. The right directional derivative of the objective is the integral of the minimum directional slope over active rows, by dominated convergence. This is also the minimum over their assignment vectors, since a minimizing row can be chosen measurably. If zero were outside the projection of the coefficient set on the free coordinates, strict separation would give a direction with positive right derivative. This contradicts the unrestricted maximum.

For any assignment with these zero coefficients write $z=M_{k,m}$. Then $z>0$, since zero injected mass would force every other mass to vanish by the flow equations. Dividing cell data by $z$ gives a flow from one unit at the root and $M_f/z=f$ forced visits. The total live mass is $L=1/z$ since the labels had total probability one. Conversely any flow with the required beta allocation yields an assignment with all free coefficients zero by dividing by $L$. Its linear functional on root-one potentials equals $1/L$. The tight assignment at the maximizing potential gives equality, hence $1/\operatorname{val}(k,n)=n\min z$. This proves the formula.

## Exact finite subset tests

For normalized allocation masses $a_i$ and first moments $b_i$ (including the forced label), require $a_i\ge0$, $\sum a_i=1$ and $\sum b_i=k/n$. Put
$$
 T(s)=\int_{1-s}^1 F_\nu^{-1}(u)\,du.
$$
Allocation is possible if and only if $\sum_{i\in I} b_i\le T(\sum_{i\in I}a_i)$ for **every subset** $I$. Necessity follows by assigning the largest beta quantiles to that subset. For sufficiency fix the masses. For any ordering of the labels, allocate consecutive quantile intervals of these lengths, highest quantiles first. The convex hull of the finitely many resulting moment vectors is attainable by randomizing the ordering. In any separating linear functional, sort its coefficients in decreasing order. Summation by parts writes the functional as the smallest coefficient times the total moment plus nonnegative multiples of the prefix moments. The subset bounds make its maximum no larger than the value achieved by that sorted interval allocation. Separation proves the assertion. The same proof works on a restricted interval after normalization, and compactness for varying masses follows from continuity of $T$. Convexity follows by mixing assignments.

Equivalently the atomic measure of label means is dominated by $L\nu$ in convex order. This means equal mass and mean and, for every $p$, the inequalities
$$
 \sum_s (y_s-px_s)^++(b_f-pf)^+\le L\,\mathbb E (U-p)^+,\qquad U\sim\nu .
$$
Indeed the left side is the largest sum of $b_i-pa_i$ over label subsets in unnormalized units, and the upper quantile integral is $T(a)=\inf_p\{pa+\mathbb E(U-p)^+\}$. These are convex constraints in the occupancy variables. The number of distinct maximizing subsets for a fixed candidate is at most the number of labels plus one, obtained by sorting the means.

## A shorter schedule after deleting a rejection

For a flow at $N=n+1$ sample its entire decision word, then delete a uniformly chosen rejection among its $R=N-k$ rejections. Conditional on the final selection position $t$, exactly $t-k$ rejections are before it. The shorter word therefore has expected last position
$$
 L'=L-(L-k)/R= (n/N)L+(k/R)(1-L/N).
$$
A word distribution can be implemented as a state flow by using its conditional decision probabilities given the cell. Thus if the longer flow is optimal, its projection has enough expected live time to reach the target $n\operatorname{val}(k,N)$. The beta constraints can still fail. Already for $k=1,N=3$, the certified $\operatorname{val}(1,3)>0.81$ gives $L'=(3\operatorname{val}(1,3)+1)/2>1.715$, whereas the maximum fully allocated two-draw live time is $2\operatorname{val}(1,2)=1+1/\sqrt2<1.708$. For the first bound, use the [contact recurrence](../single-unit-transfer/README.md). At trial $a=19/81$, iterate $2t_i^3=a+3t_{i-1}^2$ from $t_0=0$. Cubing the rational comparisons gives $t_1>48/100$, $t_2>77/100$ and $t_3>1$. The true parameter $1/\operatorname{val}(1,3)-1$ makes $t_3=1$, so it is strictly smaller than the trial. Hence full allocation of the projected live mass is too strong even in this known monotone case.

A test at the *desired* ratio avoids this excess-mass obstruction. Include forced and exhausted states in the shorter projected flow and write $x_s,y_s$ for their visits and selections, totaling $n$ and $k$. For any $r\in(0,1]$ the [full coverage condition](../../characterization.md) is equivalent to
$$
 y(I)\le k(1-r)+rn\,T\!\left(\min\{x(I)/(rn),1\}\right)
 \quad\text{for every subset of states } I.
$$
Here $x(I),y(I)$ sum the indicated variables over $I$, and $T$ uses the shorter beta distribution. Indeed the full coverage is $k-\max_I(y(I)-q x(I))$, whereas $rB_{n,k}(q)=rk-rn\mathbb E(U-q)^+$. Minimize the resulting upper bound for each subset over $q\in[0,1]$ to obtain the formula, including its clipped endpoint. It suffices to check the prefixes in decreasing order of $y_s/x_s$ among positive visits: those realize the maximum for every $q$. A transfer at ratio $r$ need only meet these inequalities; requiring full beta allocation at $L'/n$ is stronger.

There is a local lower bound on the coverage after deletion from an optimally allocated longer flow. For a longer interior cell with $b$ rejections remaining and label $p$, send a fraction $(R-b)/R$ to the shorter cell obtained by deleting an earlier rejection. This fraction applies to both types of decisions. Of the part whose past is unchanged, the remaining mass and its selection moment are $(b-1+p)/R$ and $bp/R$, respectively. To see this, deletion can hit any of the $b$ remaining rejections if the current step is a selection; only $b-1$ future rejections preserve the current step when it is a rejection. These formulas split the assigned measure into selection and rejection contributions with mean $p$, and their integrals reproduce the actual projected flow. Summation of minima gives a lower bound on the minimum of summed contributions even when different cells coalesce. Thus the original per-label contribution $\min(q,p)$ decreases by at most
$$
 \frac{1}{R}\begin{cases}
 q(1-p), & p\ge q,\\
 [q(1-p)-b(q-p)]^+, & p<q .
 \end{cases}
$$
A step already forced in the longer word remains forced and contributes $q$, including when its assigned virtual label is less than $q$. To derive the bound subtract $[(R-b)\min(q,p)+\min(q(b-1+p),bp)]/R$ from $\min(q,p)$. Reaching a newly forced boundary can provide additional slack. Comparing the integrated losses and forced contributions with $r[B_{N,k}(q)-B_{n,k}(q)]=rq\Pr(\operatorname{Bin}(n,q)<k)$ at every $q$ would suffice. The pooled beta law alone does not specify the association between $p$ and $b$ in the integral.
