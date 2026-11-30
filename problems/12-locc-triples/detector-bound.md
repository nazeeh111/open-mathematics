# An all-rank bound for pure-state detectors

For any $m\le d$ orthogonal maximally entangled states on $\mathbb C^d\otimes\mathbb C^d$, the pure-state detector inequalities hold at every Schmidt index for arbitrary auxiliary dimensions. The same is true after an orthogonality-preserving local effect whose trace-one normalization has operator norm at most $1/m$. These results concern the majorization test for a single detector input. The transformation whose existence it certifies can depend on that input.

## A fractional-index majorization bound

For a positive semidefinite matrix $X$, let $K_t(X)$ be the linearly interpolated sum of its $t$ largest eigenvalues, with zeros beyond the dimension and $K_0(X)=0$. For an integer $r$, write $N_r(X)^2=K_r(X^*X)$ for a possibly rectangular matrix $X$.

**Lemma.** Suppose $Q\succeq0$ acts on $\mathbb C^a\otimes\mathbb C^b$, with $S=\operatorname{Tr}_{\mathbb C^a}Q$. If $Q\preceq\alpha I_a\otimes S$ for some $\alpha\ge0$, then
$$
K_r(Q)\le K_{\alpha r}(S)\qquad\text{for every nonnegative integer }r.
$$
At $\alpha=1$ this is the one-sided reduction-to-majorization implication. [Hiroshima](https://arxiv.org/abs/quant-ph/0303057)

Write $Q=\sum_l q_l v_lv_l^*$ in an orthonormal eigenbasis and set $w_l=\sqrt{q_l}(I_a\otimes S^{-1/2})v_l$, where the inverse is taken on the support of $S$. The assumed bound puts the support of $Q$ inside $\mathbb C^a\otimes\operatorname{supp}S$. Thus $q_l=\langle w_l,(I_a\otimes S)w_l\rangle$. Further,
$$
\sum_l w_lw_l^*\preceq\alpha I_a\otimes\Pi_S,
\qquad
\operatorname{Tr}_{\mathbb C^a}\sum_l w_lw_l^*=\Pi_S ,
$$
where $\Pi_S$ projects onto $\operatorname{supp}S$. In particular, $\|w_l\|^2\le\alpha$ for each $l$.

In a basis in which $S$ is diagonal, list the positive eigenvalues $s_j$ in decreasing order. Put $D_{lj}=\sum_a|\langle a,j\mid w_l\rangle|^2$, with the sum over the first factor basis. Then $q_l=\sum_jD_{lj}s_j$, every column sum of $D$ is one, and every row sum is at most $\alpha$. For the $r$ largest eigenvalues of $Q$, the sum over their rows gives coefficients in $[0,1]$ of total weight at most $\alpha r$. The largest sum these coefficients can give against decreasing $s_j$ is $K_{\alpha r}(S)$. If $S=0$ the assertion follows from $Q=0$.

## Application to the detector calculation

Let $T_i$ be Frobenius-orthonormal target coefficient matrices of a common shape, with $a$ columns. Let $G_i$ be arbitrary complex $n_{\rm L}$-by-$n_{\rm R}$ matrices and set
$$
L=\sum_{i=1}^m T_i\otimes G_i,\qquad Q=L^*L,\qquad S=\sum_{i=1}^m G_i^*G_i .
$$
The partial trace of $Q$ over the $a$-dimensional target factor is $S$ by orthogonality. Factor $L=AB$ with block row $A=(T_1\otimes I,\ldots,T_m\otimes I)$ and block column $B=(I\otimes G_1,\ldots,I\otimes G_m)^T$. Then $B^*B=I_a\otimes S$ and $\|A\|_{\rm op}^2=\|\sum_i T_iT_i^*\|_{\rm op}$. Consequently
$$
Q\preceq \alpha_{\rm L} I_a\otimes S,\qquad
\alpha_{\rm L}=\left\|\sum_i T_iT_i^*\right\|_{\rm op}.
$$
For a fixed family $T_i$, this is the best constant in the reduction inequality over all auxiliary matrices. Indeed, with $G_i=|0\rangle\langle i|$ from $\mathbb C^m$ to $\mathbb C$, one has $S=I_m$ and $LL^*=\sum_i T_iT_i^*$.

The lemma and fractional Ky Fan subadditivity give
$$
N_r(L)^2\le K_{\alpha_{\rm L}r}\left(\sum_i G_i^*G_i\right)
          \le \sum_i K_{\alpha_{\rm L}r}(G_i^*G_i).
$$
Subadditivity at a noninteger index follows by interpolating the two adjacent integer inequalities. Applying the same argument to $L^T=\sum_i T_i^T\otimes G_i^T$ replaces $\alpha_{\rm L}$ by $\alpha_{\rm R}=\|\sum_i T_i^*T_i\|_{\rm op}$ in the last bound, because transpose preserves singular values. Thus that bound holds with $\alpha=\min(\alpha_{\rm L},\alpha_{\rm R})$.

For maximally entangled hypotheses $T_i=U_i/\sqrt d$, so $\alpha_{\rm L}=\alpha_{\rm R}=m/d$. When $m\le d$, the bound implies $N_r(L)^2\le\sum_i N_r(G_i)^2$ at every index. No common local ancillary dimension, ancillary rank constraint, or choice of priors is needed. The trace equality at the full index follows from $\operatorname{Tr}_{\rm target}Q=S$.

For $G_i=\sqrt{p_i}D_i$, the left side gives the cumulative squared Schmidt coefficients of the coherent detector input and the right side averages those of the desired output ensemble. These are the pure-to-ensemble majorization inequalities required for deterministic LOCC or separable discrimination. The displayed estimate establishes the inequalities even for triples that cannot be distinguished in one direction by one-way LOCC. [Gheorghiu and Griffiths](https://arxiv.org/abs/0807.2360) · [Nathanson](https://arxiv.org/abs/1310.4220)

The factor $m/d$ is attained at $r=1$. Set $G_i=\bar U_i/\sqrt{md}$, so $L=(d\sqrt m)^{-1}\sum_i U_i\otimes\bar U_i$. Each summand fixes the normalized maximally entangled vector on its domain, giving $N_1(L)^2\ge m/d^2$. The right side of the detector inequality is $\sum_i N_1(G_i)^2=1/d$, and the fractional bound gives equality in the ratio $m/d$ when $m\le d$. The same choice gives a violation when $m>d$.

## Weak first effects

Write $E$ for the trace-one normalization of a nonzero first effect in the transposed sender coordinates. Suppose the effect preserves orthogonality, so $\operatorname{tr}(EU_i^*U_j)=\delta_{ij}$. The normalized conditional coefficient matrices $T_i=U_i\sqrt E$ are Frobenius orthonormal and satisfy $T_i^*T_i=E$. The same bound therefore holds with $m/d$ replaced by
$$
\alpha=\left\|\sum_iU_i E U_i^*\right\|_{\rm op}\le m\|E\|_{\rm op}.
$$
In particular every pure-state detector inequality holds on that branch whenever $\alpha\le1$. The simpler condition $\|E\|_{\rm op}\le1/m$ suffices. Exchanging the parties gives the same statement for either initiating party.

For $m<d$, there are nontrivial binary first measurements with both branches obeying this norm bound. Among the $d^2-1$ traceless Hermitian directions, orthogonality imposes at most $m(m-1)$ real linear equations. Choose a nonzero direction $H$ in their common kernel and use $(I+\varepsilon H)/2$ and $(I-\varepsilon H)/2$ in transposed coordinates for sufficiently small $\varepsilon>0$. Both effects are positive, and their normalized operator norms are near $1/d<1/m$. Thus the pure-state detector test cannot exclude every nontrivial first effect of any ququart triple. It can still constrain stronger first effects.

A mixed detector input supported in the target span tensored with the auxiliary factors also cannot increase a convex-roof entanglement monotone on average. Decompose the input into pure states approaching the infimum defining its convex roof. Every pure component lies in the same support and satisfies the pure-ensemble inequalities just proved. Apply monotonicity to that component and the convex-roof upper bound to each mixed output of the resulting labeled ensemble. Averaging gives the claim. This observation concerns convex-roof monotones; it does not characterize arbitrary mixed-state detector transformations.
