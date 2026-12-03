# Ternary spectra in the three-generator six-site space

Consider any rank-36 projector with four-uniform normalized state, supported on the three-generator ternary space of the [six-site construction](six_frames.md). Its bit sector may be arbitrary. Its ternary marginal has rank at least **15**, and its spectrum in a particular logical stabilizer basis has the additive form
$$
 p_{ijk}=1/27+f(i)+g(j)+h(k),\quad i,j,k\in\mathbb F_3 ,
$$
for real zero-mean functions f,g,h.

To see this, write a physical ternary Weyl label as six pairs $(p_i,q_i)$. A logical Weyl preserving the space must obey $\sum_i p_i=\sum_i q_i=\sum_i(x_iq_i-y_ip_i)=0$ over the ternary field. Its logical label is unchanged by adding constants to each component or by adding a multiple of the site coordinates $(x_i,y_i)$. A representative has weight at most four exactly when two coordinates can be made zero simultaneously, equivalently when $(p_i-p_j,q_i-q_j)$ is proportional to $(x_i-x_j,y_i-y_j)$ for some i,j. Such a nonidentity logical operator has zero expectation by four-uniformity.

The [enumeration](six_ternary_spectrum.py) fixes the first pair to zero by a constant shift, tests every subsequent pair against the proportionality condition and checks the normalizer equations. The six surviving nonidentity logical labels are three pairs of negatives. They commute and span 27 labels including identity, so the three projective lines are independent. Their joint eigenspaces are one-dimensional: the nonidentity logical Weyls have zero trace, and character inversion gives all 27 characters with equal multiplicity. Expanding the ternary density in the logical Weyl basis now gives the displayed sum of one-coordinate functions.

If any diagonal entry is zero, the zeros are the Cartesian product of the minimizers of the three functions, by nonnegativity of every entry. Hence the number of zeros belongs to $\{1,2,3,4,6,8,9,12,18,27\}$. Together with the [unrestricted rank lower bound of 13](six_sector.md), this leaves rank at least 15. In the rank-15 case the three minimizer counts are 2,2,3. The distribution then has the form $a\mathbf1_{i=i_0}+b\mathbf1_{j=j_0}$ up to relabeling, with $a,b>0$, $a+b=1/9$. Its purity is $9(a+b)^2-12ab\ge2/27$. The six-site partial-transpose negativity bound therefore gives negativity at least $1/4$ for that case. Whether even one rank-36 projector in this space realizes the code equations remains open.
