# Perturbations of a monomial matrix

Suppose A is invertible and differs from an invertible monomial matrix by a matrix of rank r. A has a nowhere-zero point whenever q ≥ 2r+1 and q ≥ 4. This covers rank-two perturbations over F_5 in every dimension. This is a sufficient condition with no priority claim.

Left multiplication by the inverse monomial matrix preserves output nonvanishing. Thus write A=I+UV with V an r-by-n matrix of full row rank and U of size n-by-r. The case r=0 is immediate. Choose a column basis P for V and denote its complement by N. Use t=Vx and z=x_N as independent coordinates. Then x_P=V_P⁻¹(t−V_N z) and y=x+Ut.

Call a pivot fixed if its row in V_P⁻¹V_N vanishes, and write c for the number of fixed pivots. At each fixed pivot both x_i and y_i are nonzero linear forms in t (as forms). Indeed (t,z) parameterizes the whole input bijectively, and invertibility of A makes every output coordinate a nonzero form.

If c=0, choose t=0 so that y=x. Choose the z coordinates independently and uniformly from the nonzero field elements. Each of the r pivot coordinates is a nonconstant affine function of z. Conditional on all but one variable with nonzero coefficient, its probability of vanishing is at most 1/(q−1). The union bound gives r/(q−1)<1.

If c>0, the at most 2c proper hyperplanes in t from fixed inputs and outputs cover at most 2c q^(r−1) < q^r points. Fix t outside them. Choose each z_i uniformly outside {0,−(Ut)_i} for i in N. This satisfies both conditions in each nonpivot coordinate. For each mobile pivot, both its input and output depend with nonzero coefficient on at least one z_i. As above the probability of either of its two bad equalities is at most 2/(q−2). The total failure probability is at most 2(r−c)/(q−2)<1. This proves existence and gives a finite search in the indicated sets. Dimension alone supplies no bound on r for an arbitrary A.
