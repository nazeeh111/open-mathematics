# Deforming the rational 48-product scheme

**Partial results.** Any 47-product rational algorithm can retain at most 42 of the original 48 distinct products of a left and a right input form, up to nonzero scalars. All output matrices may change. The same bound holds for any choice of two of the three factors. A separate obstruction covers an entire rational parameter family with continuously varying factors. A calculation of the local equations finds ten directions after fixing the standard symmetries. All ten extend simultaneously through order two. The exact 47-product question remains open.

## Keeping two factors of a published term

Use the stored DPS baseline and call its terms $a_r\otimes b_r\otimes c_r$, with the modes permuted as desired. Set $p_r=b_r\otimes c_r$ and $S=\operatorname{span}\{p_r\}$. The 48 paired matrices are independent as checked in [the original flattening audit](../local_rank.py).

The only projective rank-one points of $S$ are the 48 original lines. Indeed, for $M=\sum_r\lambda_r b_rc_r^T$, its matrix of order-two minors is
$$
\bigwedge^2 M=\sum_{r<s}\lambda_r\lambda_s(b_r\wedge b_s)(c_r\wedge c_s)^T.
$$
The [exact checker](pair_locus.py) flattens these 1,128 matrices into vectors and computes rank 1,128 modulo three in every ordering. The baseline coefficients have denominators coprime to three, so independence holds over the rationals. If $M$ has rank one, all pairwise products $\lambda_r\lambda_s$ vanish. This proves the claim.

Suppose a candidate of length at most 47 uses $s$ distinct original paired lines. Quotient the paired matrix space by their span. Write $k=48-s$. In the quotient the target has flattening rank $q$ equal to the dimension spanned by the $k$ missing first factors: the corresponding paired matrices still give independent quotient vectors. There are at most $47-s=k-1$ other terms. If there are only $q$ of them, their paired images span precisely the target slice image, which lies in the image of $S$. Their paired matrices would therefore all belong to $S$. By the preceding rank-one test this would give a decomposition using only original paired lines. Each of the 48 independent original lines requires its own nonzero first coefficient to reproduce the target. Fewer than $q$ terms are excluded directly by the flattening. Hence $q+1\le k-1$.

This would require at least two independent linear relations among the $k$ missing factors. We bound the nullity on at most five columns by reducing modulo three. Every set of nullity at least two contains two different minimal dependency supports (take two fundamental circuits with respect to a maximal independent subset). The shortest union of two distinct circuits among those of size at most six has size six in each mode. The checker enumerates the circuits by meeting equal signed sums on disjoint supports. Thus for $k\le5$ the nullity modulo three, and hence over the rationals, is at most one. It follows that $s\le42$. A term with two unchanged factor directions can have an arbitrary coefficient and an arbitrary remaining factor throughout this argument. [Audit results](pair-locus.txt)

## Mixing coefficients from a parameter family

Li, Wang and Hu give an exact 48-product family with parameter $t\ne0$. Their third factor follows the trace convention. We transcribe the 144 matrices in order into [curve.txt](curve.txt), storing three successive lines per slot, with row-major coordinates. [Paper, Appendix A](https://arxiv.org/html/2607.15069v2#A1)

The [Laurent checker](laurent.py) compares all 4,096 tensor coefficients as Laurent polynomials. The family equals the ordinary trace tensor identically. Its first forms are constant. Write its other factors as $v_r(t)=\sum_i v_{ri}t^i$ and $w_r(t)=\sum_j w_{rj}t^j$, with exponents in $\{-1,0,1\}$. We tried choosing the right and output factors independently from the coefficient spans of each slot. Arbitrary mixtures within those spans and arbitrary first forms still require 48 products:

- Let $N$ span all $v_{ri}\otimes w_{rj}$ with $(i,j)\ne(0,0)$. Its rational dimension is 56. Adding the 48 constant products increases the dimension to 104. [Exact elimination](paired_space.py)
- In the quotient by $N$, let $q_r$ denote the image of the constant product in slot $r$. An arbitrary pair of factors from the two spans for slot $r$ maps to a multiple of $q_r$. The target maps to $\sum_r u_r\otimes q_r$. Its first coefficients are nonzero and the $q_r$ are independent. Every slot must therefore occur.
- A 47-product scheme must in fact use at least two terms outside this family of allowed pairs. With only one such term, at least two slot labels would be missing. Quotient out the represented $q_r$ and contract on the paired side. The target image contains the two missing first forms, which are nonproportional as checked by the script. The one remaining simple tensor has image dimension at most one.

Choosing a right factor from one slot and an output factor from another can escape this restriction. A pole in the family also requires analysis of its individual summands before interpreting any endpoint as an algorithm.

[Cross-slot recombination and parameter limits](cross-slots.md) treats all 2,304 ordered slot choices and the right and output dictionaries at every nonzero rational parameter.

## Local equations beyond the displayed curve

The paper reports Jacobian rank 2,153 and orbit tangent dimension 141 for the DPS scheme. It exhibits one explicit rational curve and gives numerical deflation evidence concerning the full local dimension. [Paper, Section 5.2.1](https://arxiv.org/html/2607.15069v2#S5.SS2.SSS1)

We computed rational quadratic approximations in a coordinate slice. Scale all baseline factors by eight, giving integral entries and target $8^3T$. Rescaling back recovers the original problem. Let $J$ be the differential of the sum of the 48 tensor products. Infinitesimal term rescalings and changes of bases in the three matrix spaces give symmetry directions. Elimination modulo three selects 141 coordinate values detecting independent symmetry directions. Hold these coordinates fixed. Elimination on the remaining columns finds a 2,153-row square minor invertible modulo three. This leaves ten free coordinates.

The [checker](jet_search.py) constructs ten independent integral vectors $h_i$ satisfying $Jh_i=0$ exactly; their free coordinates form 16 times the identity. In this slice they exhaust the rational kernel by the minor bound. Put $h(x)=\sum_i x_i h_i$. For each of the 55 quadratic monomials $x_i x_j$, solve for a correction $g_{ij}$ in the minor columns such that $Jg_{ij}$ cancels the quadratic coefficient of the tensor of $f+h(x)$. For mixed coefficients the computation subtracts the two diagonal evaluations from the evaluation at $h_i+h_j$. The rational corrections have common denominator four. Floating-point linear solves propose the coefficients; integer tensor contractions check all the resulting equations. Hence the scheme with factors
$$
f+h(x)+\sum_{i\le j}g_{ij}x_ix_j
$$
satisfies the multiplication identity modulo terms of total degree at least three. Higher orders are still required to obtain an exact parameter family.

We tested the literal quadratic approximations along 100 lines: the ten coordinate axes and the sums and differences of two distinct coordinate vectors. Along each line, divide the 4,096 residual polynomials by $t^3$. In all cases their gcd over the rationals was one. No nonzero parameter on these particular quadratic approximations gives an exact scheme. An exact deformation with additional higher-degree terms remains possible. [Polynomial test](rays.py) · [Run output](jets.txt)

Run `python3 laurent.py`, `python3 paired_space.py` and `python3 pair_locus.py` in this folder for the exact family and pair-space checks. With NumPy installed, run `VECLIB_MAXIMUM_THREADS=1 python3 jet_search.py` for the quadratic calculation.
