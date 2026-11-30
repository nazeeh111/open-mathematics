# Universal bilinear output with two-step augmentation

Let $H$ and its dimension-100 cyclic module $V$ be those of the [class-nine construction](bilinear_residual.md). Write $e$ for the cyclic vector and let $I$ be the augmentation ideal of $\mathbb F_2H$. Consider any bilinear extension of the vector group with output an $H$-module $W$, bilinear law $f:V\times V\to W$, and action $h(v,z)=(hv,hz)$. Assume $I^2W=0$ and $f(e,e)=0$ so the first marker is square-one.

Every such equivariant bilinear law factors through
$$
     T/(I^2T+\langle g(e\otimes e):g\in H\rangle),\qquad
     T=V\otimes_{\mathbb F_2}V,
$$
with the diagonal $H$-action on $T$. The [verifier](tensor_bilinear.py) constructs this quotient in the tensor basis from the 100 canonical coordinates of $V$. It adds the $H$-orbit of $e\otimes e$ and, for each pair of marked generators $s,t$, the images of all elementary tensors under $(1+s)(1+t)$. These images span $I^2T$: the marked differences generate $I$ as a right ideal, and applying that fact twice gives $I^2=\sum_{s,t}(1+s)(1+t)\mathbb F_2H$. The repeated-index terms vanish because each marker is square-one.

The eighth lower-central subgroup of the lifted subgroup projects into $I^7V$, and $H$ fixes this layer. Commuting a lift with a complementary marker therefore contributes an augmentation difference of its $W$-coordinate. A second commutator kills that contribution by $I^2W=0$. Its commutator with the first marker instead contributes the skew output $f(w,e)+f(e,w)$, for $w\in I^7V$. A further complementary marker $s$ applies $1+s$ to that output. In the universal tensor coordinates this value is
$$
         w\otimes(e+se)+(e+se)\otimes w.
$$
Commuting an output element with a vector gives the identity. Thus these tensors capture all potential degree-ten values of the generated lifted subgroup.

The row calculation finds rank 1047 for the marker orbit and rank 9724 for the combined relation subspace of the 10000-dimensional tensor space. The universal quotient has dimension 276. The 36 independent degree-ten test tensors before reduction all vanish in this quotient. This rules out a class-ten witness for the specified split bilinear output with $I^2W=0$. No square-one pair equations are needed, and outputs with $I^2W\ne0$ are outside this test.

Run `python3 tensor_bilinear.py` to reproduce the ranks.
