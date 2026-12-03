# Uniform rejection deletion from five draws to four

Fix capacity two. For each length-five decision word, delete one of its three zeros uniformly and retain the order of the other positions. This gives a linear projection $D$ from distributions on five-draw words to distributions on four-draw words.

For a word distribution $\pi$ define its ordered-cut guarantee by
$$
R_n(\pi)=\inf_{p,\,0<q\le1}\frac{\sum_w \pi(w)L_n(w,p;q)}{B_n(q)},
\qquad
L_n(w,p;q)=H(w,p)+q\bigl(2-H(w,p)+J(w,p)\bigr).
$$
Here $H$ and $J$ count the strictly earlier selections and rejections, respectively, against comparator $p$. The [ordered-cut characterization](../README.md) gives $\operatorname{val}(2,n)=\max_\pi R_n(\pi)$.

The certificate proves $R_4(D\pi)\ge R_5(\pi)+\delta$ for every five-draw word distribution $\pi$, with $\delta=7/10000$. In particular the worst-case ratio decreases strictly from four draws to five.

## Certificate

Divide $[0,1]$ into forty equal intervals. For an interval $[\ell,h]$, let
$$
T(q)=B_4(\ell)+B_4'(\ell)(q-\ell).
$$
The derivative is $B_4'(q)=4[(1-q)^3+3q(1-q)^2]$ and is nonincreasing on $[0,1]$. Thus $T$ is nonnegative on the interval and bounds $B_4$ from above.

For each short comparator $p$, interval, and endpoint $q$ with $T(q)>0$, the certificate specifies a convex combination with weights $\lambda_i$ of long comparators and layers $(p_i,q_i)$, with long layers in $\{1/80,\ldots,80/80\}$. The verifier checks the following inequality for every five-draw word $w$.
$$
\frac{\mathbb E_{v\sim Dw}L_4(v,p;q)}{T(q)}
\ge \delta+\sum_i\lambda_i\frac{L_5(w,p_i;q_i)}{B_5(q_i)}.
$$
All coefficients are rational and the weights have denominator $10^7$. If $T(q)=0$, then $q=0$ and the same inequality after multiplication by $T(q)$ follows from $L_4(v,p;0)=H(v,p)\ge0$.

At either endpoint, averaging over $\pi$ makes each long ratio on the right at least $R_5(\pi)$. After multiplying by $T(q)$, the resulting lower bound on the short cut is affine in $q$, as is the short cut itself. The same inequality therefore holds throughout the interval, even if the convex weights differ between endpoints:
$$
\sum_v (D\pi)(v)L_4(v,p;q)
\ge T(q)\bigl[R_5(\pi)+\delta\bigr]
\ge B_4(q)\bigl[R_5(\pi)+\delta\bigr],
$$
where $R_5(\pi)\ge0$ since every cut is nonnegative. Taking the infimum over $p$ and $q>0$ proves the claim. This certificate places no order restriction on the input word distribution.

Run the verifier with Python 3 from this directory using `python3 verify.py`. It needs only the standard library. To regenerate the weights, use `python3 verify.py --generate` in an environment with NumPy and SciPy. The linear programming solver is used to discover the weights. The proof uses only the rational replay of the stored weights.
