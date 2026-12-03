# Independent thinning of size-biased layer odds

Let $n>k\ge1$, $m=n-k$, and $N=n+1$. Write $H(p)=c+\int_0^p Q(u)\,du$ for the integrated upper quantile of a compact law. Its total mean is $\mu=H(1)$ and $c$ is its escaped mean. The following transformation preserves both $\mu$ and $c$. Its prophet satisfies the exact identity
$$
 \frac{P_{N,k}(TH)-k\mu}{N-k}=\frac{P_{n,k}(H)-k\mu}{n-k}.
$$
It is the unique independent multiplier of size-biased survival odds in $[0,1]$ with this identity for every input. The [finite replay](example.md) and the [large-horizon calculation](asymptotic.md) show that this identity does not guarantee an online-to-prophet ratio decrease for all input laws.

## Transform and composition

Draw $S\sim\operatorname{Beta}(m,1)$, set $w=p+(1-p)S$, and define
$$
 TH(p)=\frac{m+1}{m}\mathbb E[w H(p/w)]-\frac{\mu p}{m}.
$$
To see the prophet update, draw $p\sim\operatorname{Beta}(k,m+1)$ independently. The vector $(p,(1-p)S,(1-p)(1-S))$ is Dirichlet with parameters $(k,m,1)$ by the independent-gamma representation. Consequently $w\sim\operatorname{Beta}(n,1)$ is independent of $p/w\sim\operatorname{Beta}(k,m)$. Use $P_{n,k}=n\mathbb E_{\operatorname{Beta}(k,m)}H$ and $(n+1)\mathbb E p=k$ to get the displayed identity.

The map fixes constants. On the hinge $H_s(p)=\min(p,s)$ with $0<s<1$ it equals
$$
 TH_s(p)=\min(p,s)+\mathbf1_{p<s}\frac{p(1-s)}{m}
 \left[1-\left(\frac{p(1-s)}{s(1-p)}\right)^m\right],
$$
with the correction taken only on $p<s$. Indeed $w H_s(p/w)=\min(p,sw)$, and for $p<s$ its expected shortfall from $p$ is $s(1-p)\mathbb E(d-S)^+$ with $d=p(1-s)/[s(1-p)]$. For $s=1$ the transform fixes the linear function $p$.

More explicitly, write $H=c+\int\min(p,s)\,d\ell(s)$, taking $s$ as the survival probability at a reward height and $d\ell$ as its width. Weight each layer by its mean contribution $s\,d\ell(s)$. For a layer with $0<s<1$ draw $A\sim\operatorname{Beta}(m+1,1)$ independently and set
$$
 \frac{s'}{1-s'}= A\frac{s}{1-s}.
$$
Carry this layer's mean contribution to $s'$ and divide by $s'$ to get its new width. This gives the hinge displayed above: $TH_s(p)=s\mathbb E\min(1,p/s')$, obtained by splitting the integral at $A=d$. Keep deterministic layers $s=1$ fixed. Thus the transform is an integrated quantile of a nonnegative law. The transported size-biased measure has the same finite total mass $\mu-c$, so the resulting quantile is integrable even for an unbounded body. Dominated convergence with respect to this finite measure shows that its contribution vanishes at $p\downarrow0$. Ordinary laws remain ordinary. Iterating from $n$ to $n+j$ multiplies the odds by an independent $\operatorname{Beta}(m+1,j)$ variable: the integer moments of the product telescope to those of this beta law.

## Uniqueness of the multiplier

Suppose an arbitrary independent multiplier $A\in[0,1]$ preserves the normalized prophet identity for every individual layer. Interpret zero odds by the continuous endpoint value. For $z=s/(1-s)$ put
$$
 \phi_{n}(z)=\frac{B_{n,k}(s)/s-k}{m}
 =\frac1m\sum_{i=k}^{n-1}\Pr(\operatorname{Bin}(i,s)<k).
$$
The last equality counts expected accepted Bernoulli hits one trial at a time up to capacity. The identity requires $\mathbb E\phi_N(zA)=\phi_n(z)$ for every $z>0$. Each binomial tail in the sum has derivative with respect to $z$ equal to $-k\binom ik z^{k-1}/(1+z)^{i+1}$. Expanding for $|z|<1$ and summing the binomial coefficients gives the nonzero coefficient at every degree $d\ge k$:
$$
 [z^d]\phi_n(z)=\frac{(-1)^{d-k+1}k}{md}\binom dk\binom{m+d}{d+1}.
$$
Uniform convergence on compact subintervals of $|z|<1$ allows coefficient comparison under the expectation. Taking the ratio of the two coefficients gives $\mathbb EA^d=(m+1)/(m+1+d)$ for every $d\ge k$. Thus the measures $x^k\,d\mathcal L(A)$ and $x^k\,d\operatorname{Beta}(m+1,1)$ agree on all polynomials, hence on continuous functions by polynomial approximation. The original laws agree on $(0,1]$ and their equal total mass fixes the atom at zero. This proves uniqueness within the stated class. Moreover, if the multiplier is positive almost surely and the transformed single-layer prophet per unit mean is required to be *any* fixed affine function of the original one for every layer, the endpoints already force this identity. At zero odds the two limiting prophet values per unit mean are $N$ and $n$, while at infinite odds both limits are $k$. Dominated convergence applies since each per-mean value lies between $k$ and its horizon.

The [Lean 4 check](lean/README.md) proves the binomial convolution and the adjacent coefficient ratio used here. The derivative and the compact moment-uniqueness argument are in the written proof.
