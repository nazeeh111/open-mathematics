# What would certify deletion for every horizon?

Write $L_n(w,p;q)=kq+(1-q)H(w,p)+qJ(w,p)$ as in the [word game](README.md), and let $R_n(\pi)$ be its infimum over all comparator words and positive layers after averaging over $w\sim\pi$ and dividing by $B_n(q)$. Fix $N=n+1$ and a stochastic map $D$ from long to short words. For each short comparator $p$ and $q>0$ define the vector
$$c_w=\mathbb E_{v\sim Dw}L_n(v,p;q)/B_n(q).$$
Define $U$ to contain every vector $(L_N(w,p';q')/B_N(q'))_w$ for long comparators $p'$ and $0<q'\le1$. For any constant $d$ the all-distribution comparison $R_n(D\pi)\ge R_N(\pi)+d$ is equivalent to the following condition for every short $p,q$:
$$c-d\mathbf1\ \in\ \overline{\operatorname{conv}(U)+\mathbb R_+^{\binom Nk}}.$$
Indeed, taking expectations against any probability vector preserves the required inequality on this closed set. Outside the set, strict separation gives a nonzero linear functional whose value at the excluded point is below its infimum on the set. Its coefficients must be nonnegative since the set contains the whole increasing orthant above each of its points. Normalizing gives a probability vector violating the comparison. This argument also covers limits of positive layers tending to zero.

The [five-to-four certificate](five-to-four/README.md) constructs finite convex combinations explicitly. For general $k,n$ the desired monotonicity is equivalent to the *existence* of some such stochastic map at $d=0$. In the forward direction the constant map to an optimal short distribution suffices. Uniform deletion of a rejection specifies a particular map that can be tested without knowing either optimum.

## An exact coupling identity

Let $R=N-k$. Delete uniformly one of the $R$ rejections of a fixed long word $w$. To lift a fixed short comparator $p$, choose $e$ uniformly in $1,\ldots,R$ and insert an extra rejection immediately after its $e$th rejection for $e<R$; for $e=R$ append it at the end. Write $a_l$ for the number of ones preceding the $l$th zero of $w$, $d_l$ for the analogous quantity in $p$, and $d_R=k$. Then
$$
\mathbb E L_n(Dw,p;q)
=\mathbb E L_N(w,p^{+};q)
-\frac qR\sum_{l=1}^{R}\mathbf1_{a_l<d_l}.
$$
To check the selection counts, let $b,c$ be the counts of preceding zeros at the same selection rank in $w,p$. The probabilities of $b-\mathbf1_{D\le b}<c$ and $b<c+\mathbf1_{e\le c}$ agree. For rejection rank $l<R$, deleting a zero compares $d_l$ with $a_l$ with probability $(R-l)/R$ and with $a_{l+1}$ with probability $l/R$. Under insertion the combined coefficients of the same comparisons are $(R-l+1)/R$ and $l/R$, respectively, because duplicating rank $l$ creates two comparisons. Appending also contributes $\mathbf1_{a_R<k}/R$. This proves the identity.

The change in the benchmark is $B_N(q)-B_n(q)=q\Pr(\operatorname{Bin}(n,q)<k)$. The word-dependent residual in the identity need not have this size: for a word beginning with all $R$ rejections and a comparator beginning with all $k$ selections, the residual equals $q$ even for $q$ close to one. A proof from a fixed insertion law would need to account for slack in the other inequalities. The finite certificate uses mixtures over comparator words **and different layers**.

## Conditions at an active interior layer

Let a feasible short distribution certify ratio $r>0$. Suppose one of its comparator slacks vanishes at $0<q<1$. Write $h=\mathbb E H(W,p)$ and $j=\mathbb E J(W,p)$. Tangency to the differentiable benchmark gives
$$k-h+j=rB'_n(q),\qquad h=r k\Pr(\operatorname{Bin}(n,q)\ge k+1).$$
For the second identity, $h=r(B_n-qB_n')$, and the contribution of counts up to and including $k$ to $B_n$ equals $nq\Pr(\operatorname{Bin}(n-1,q)\le k-1)$. If the comparator begins with $A$ selections then $h\le k-A$, since none of those first $A$ selections can occur strictly earlier. These are necessary conditions on binding comparators at positive interior layers. The exclusion of an arbitrary word distribution by the seven-to-six example does not decide whether horizon transfer can instead be proved from optimality conditions.
