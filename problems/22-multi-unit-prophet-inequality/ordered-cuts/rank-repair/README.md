# A fixed rejection-rank repair from nine draws to eight

With two slots, take any optimal nine-draw full quantile flow. Sample its decision word and delete one rejection. Choose its rank among the seven rejections independently of the word, with probabilities
\[
 \frac{1}{10^6}(90594,\ 178053,\ 128983,\ 164887,\ 202050,\ 132264,\ 103169).
\]
The simpler rule assigning weight \(2/8\) to the second rejection and \(1/8\) to every other rejection already guarantees the full coverage ratio \(217/250=0.868\). The displayed seven-weight rule guarantees a **full** coverage ratio of at least \(87/100\), strictly above the certified nine-draw upper bound \(868/1000\). The claim applies to every word distribution inducing an optimal long flow, even if the flow or its word representation is nonunique.

Run the rational replay in this directory with

    python3 verify.py

The data specify one near-optimal beta potential, 19 ordered cuts, and nonnegative rational multipliers. Only the accepted rational bounds enter the proof.

## Enclosing all optimal long flows

Write \(x_{a,b}\) for the probability that selection \(a\) precedes rejection \(b\). For \(k=2,N=9\) there are \(14\) such coordinates. The [beta-potential verifier](../../extremal/beta-potentials/README.md) bounds the true long ratio between rational numbers \(r_-\) and \(r_+\) with \(0.86736<r_-\le r_+<0.868\).

An optimal full flow satisfies every [ordered-cut inequality](../README.md) at \(r_-\), since each individual cut dominates the full coverage. Each of the stored cuts has form \(A_i\cdot x\ge b_i\). For a coordinate bound in direction \(u=\pm e_j\), the proof uses nonnegative weights \(\lambda_i\) and the inequality
\[
 u\cdot x\ge \sum_i\lambda_i b_i+
        \sum_{\ell=1}^{14}\min\!\left(0,u_\ell-\sum_i\lambda_i A_{i,\ell}\right).
\]
The last sum bounds the residual linear term because every race coordinate is in \([0,1]\). The replay gives a box enclosing every optimal long flow, with all coordinate widths below \(10^{-5}\).

## Projecting and certifying the full coverage

Let \(\Theta_b\) be the total probability of deleting one of the first \(b\) rejection ranks. The short race coordinate is
\[
 x'_{a,b}=(1-\Theta_b)x_{a,b}+\Theta_b x_{a,b+1}.
\]
Indeed, the short \(b\)-th rejection was the long \(b\)-th or \((b+1)\)-st according to whether the deleted rank exceeded \(b\). This formula transfers the long coordinate box to the short schedule independently of its word representation.

With \(a\) accepted and \(b\) rejected before a short live decision, the selection and visit masses are
\[
 y_{a,b}=x'_{a+1,b+1}-x'_{a+1,b},\qquad
 v_{a,b}=x'_{a,b+1}-x'_{a+1,b}
\]
at an interior state. These follow by counting respectively the \(a+1\)-st selection at rejection count \(b\) and either decision at the cell. Use the boundaries \(x'_{0,b}=1\), \(x'_{a,0}=0\) for \(a>0\), and \(x'_{a,7}=1\). At the forced boundary \(b=6\), the visit and selection masses both equal \(1-x'_{a+1,6}\).

Apply the two endpoint combinations in each difference to get lower masses \(\underline y_{a,b},\underline v_{a,b}\). The exact full coverage is at least
\[
 A_-(q)=\sum_{a,b}\min(\underline y_{a,b},q\,\underline v_{a,b}).
\]
This lower function is concave piecewise affine with rational breakpoints. The verifier checks each of its 13 affine pieces against \((87/100)B_{8,2}(q)\) on the entire unit interval by [exact polynomial separation](../separation.py). The same procedure checks the simpler rule's 13 pieces at \(217/250\). Taking their lower envelope gives the bound for every positive quantile layer. The result is a fixed rank repair for this pair, with no dependence on which optimal long flow is chosen.

## A general test for rejection-rank rules

For any $R=N-k$ fix rank probabilities $w_1,\dots,w_R$ independently of the sampled long word. For each optimal long full-coverage flow $X$, the projected short visiting and selecting masses $x'_s(w,X),y'_s(w,X)$ are linear in $w$ when $X$ is fixed, by the race-coordinate formula above. Thus the rank distributions that transfer the longer guarantee for **every** optimal long flow form a closed convex subset of the simplex. More explicitly, write $r=\operatorname{val}(k,N)$ and $n=N-1$. For each optimal $X$, each $q\in(0,1]$, and each set $I$ of short states, impose
$$
 \sum_{s\in I} y'_s(w,X)+q\sum_{s\notin I}x'_s(w,X)\ge r B_{n,k}(q).
$$
The minimum of the left side over $I$ is precisely full coverage. Holding the triple $(X,q,I)$ fixed gives an affine inequality on the simplex, so simultaneous feasibility is exactly the desired rank-rule transfer.

If no common rank distribution succeeds, at most $R+1$ triples suffice to certify this in principle. Compactness first gives a finite infeasible subfamily. Finite linear minimax gives a convex combination of its slack vectors (one component per deterministic deletion rank) which is strictly negative in every component. Carathéodory's theorem in $\mathbb R^R$ leaves at most $R+1$ triples with the same combined vector. This criterion assumes the long flows entering the triples are optimal. It supplies no proof that such a distribution exists for every pair of horizons.
