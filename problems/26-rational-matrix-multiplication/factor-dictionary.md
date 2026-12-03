# Retaining an entire factor dictionary

A 47-product rational algorithm must use a new projective factor in **each**
of the three modes relative to the Dumas–Pernet–Sedoglavic scheme archived
here. In particular, retaining the 48 possible left input forms, with
arbitrary rational rescalings, repetitions and omissions, already costs at
least 48 products even if every right input form and output matrix may change.
The assertion also holds with the right or output dictionary in place of the
left one.

## Two inequalities

Use row-major coefficients $U_{ij},V_{kl},W_{mn}$ for a term. The target
coefficient is $\delta_{jk}\delta_{im}\delta_{ln}$. Give the coefficient
matrix row index $(i,k,l)$ and column index $(j,m,n)$. The target becomes a
64-by-64 permutation matrix. A term becomes a Kronecker product of $U$ and
the outer product of the flattened $V,W$, up to permutation of coordinates.
For nonzero terms its matrix rank is $\operatorname{rank} U$. Consequently
$$
\sum_s \operatorname{rank} U_s \ge 64.
$$
For $V$ take row index $(k,m,n)$ and column index $(l,i,j)$.
For the stored output $W$ take row index $(n,i,j)$ and column index $(m,k,l)$.
These permutations give the same inequality in each mode.

For the left mode, contracting with any rank-one probe $A=pq^T$ gives the map
$B\mapsto AB$ of rank four. At least four terms must evaluate nontrivially
on $A$. Similarly $A\mapsto AB$ has rank four for a rank-one right probe,
and contracting the output against $pq^T$ gives the rank-four bilinear form
$p^T AB q$. Given eight rank-one probes in a mode, let $m(F)$ count those on
which a coefficient matrix $F$ has nonzero entrywise pairing. It follows that
$$
\sum_s m(F_s)\ge 32,\qquad
\sum_s\big(\operatorname{rank} F_s+m(F_s)\big)\ge 96.
$$

In each mode of the archived scheme, there are eight probes making
$\operatorname{rank} F+m(F)=2$ for **every** dictionary factor. The eight
supports are disjoint four-sets covering precisely the 32 rank-one slots.
The other 16 matrices have rank two and vanish on all eight probes.
The [exact checker](factor_dictionary.py) reconstructs the probes, measures
all 48 matrix ranks over the rationals and checks every incidence. The
[certificate](factor-dictionary.txt) displays the probe vectors and one-based
slots. Nonzero rational rescaling preserves both quantities. Thus a
decomposition restricted in the stated mode has $2r\ge96$.

The same lower bound holds for an enlarged set of rational forms, consisting
of *all* matrices $F$ satisfying $\operatorname{rank} F+m(F)\le2$ with
the listed probes. For an unrestricted 47-term decomposition in each mode
the sum of $\operatorname{rank} F_s+m(F_s)-2$ must be at least two.
These inequalities permit factors outside the enlarged sets.

## Consequence for the 16-term residual

In each regrouping the published 48 terms have matrix ranks summing to
$32+2\cdot16=64$, which equals the target matrix rank. Subadditivity then
forces equality separately on every subset of terms. In particular the
16-term residual on the rank-two slots has regrouped rank 32 in all three
modes. A decomposition of this residual into 15 products must therefore
have factor matrix ranks summing to at least 32 in each mode. Even if
fourteen of the factors have rank two, the remaining one must have rank
four. With no rank-four factor, at least two factors must have rank three.
The ranks here refer to the original four-by-four coefficient matrices.

Run `python3 factor_dictionary.py` from this directory to regenerate the certificate.
