# A modulo-four rank obstruction with five unprescribed terms

Suppose 42 rational summands have the prescribed good reductions from one
of the five schemes. After they are subtracted, the integral tensor $H$
remaining has rational rank at most five. Let $H_0$ be the zero-one lift of
the sum on the five remaining binary slots (lift the factors before adding).
Then $D=(H-H_0)/2$ has entries in $\mathbb Z_{(2)}$, even if every summand
in the proposed decomposition of $H$ has a pole.

## A necessary equation

For integral matrices $M_0$ and $M=M_0+2N$ over $\mathbb Z_{(2)}$ suppose
both rational ranks are at most $d$ and the binary rank of $M_0$ is $d$.
For any left and right null vectors $l,r$ of the binary reduction,
$l^T N r=0$ modulo two, using any lifts of the vectors.
Indeed a unit $d$-minor gives invertible row and column operations over
the local ring taking $M_0$ to a block identity with zero complementary
block. In these coordinates the upper-left block of $M$ remains invertible,
and both off-diagonal blocks are divisible by two. The rational rank bound
forces the lower-right block to be their product with the inverse of the
upper-left block between them. This product is divisible by four. This
proves the asserted bilinear equation on the two kernels.

Choose a mode and denote its factors by $a$, with $b,c$ the following
factors in cyclic order. For a three-row integer matrix $P$ apply the
linear map
$$
K_P(a\otimes b\otimes c)=[Pa]_\times\otimes(cb^T),
$$
where the first block is the cross-product matrix. On a simple tensor the
matrix rank is at most two. Therefore $M_0=K_P(H_0)$ and $M=K_P(H)$ satisfy
the rational rank bounds with $d=10$. Keep only projections that attain
binary rank ten. This test uses the actual residual on the five slots.

If $y$ annihilates their five binary $b$ factors and $z$ annihilates
their five binary $c$ factors, then $e_t\otimes y$ is a right null vector
and $e_h\otimes z$ a left null vector for $M_0$ modulo two for every $h,t$.
Choosing distinct $h,t$ selects one of the three rows $p$ of $P$. The
matrix equation above now reads $D(p,y,z)=0$ in the chosen cyclic ordering.
When accepted projection rows together span all 16 covectors, this forces
$D(x,y,z)=0$ for every $x$. The checker uses this conclusion only after
verifying the span. A projection chosen by the deterministic random generator
has proof value only through its verified rank.

## Compatibility with the 42 terms

In each good slot expand the rational factors modulo four as the binary seed
factors plus twice arbitrary binary corrections. By the definition of $D$,
each of the equations just obtained evaluates the linearized correction
system of [the modulo-four test](README.md), with target the half-error
of the full zero-one seed. Even if the checker retains dummy variables for
the five other slots, their coefficients vanish: each derivative term keeps
at least one of the two factors annihilated by $y,z$. No correction bits
are assigned to a rational term with a pole.

Binary elimination returns a contradiction for all 46 five-sets left over
by the specialization test: 21 for AT47, four for KM47, six for C3, and
15 for C4. The specialization test already covers every five-set for C5.
Together the two tests cover every choice of the 42 matching terms in
each scheme. Schemes with fewer such matches or different binary reductions
remain possible.

Run `python3 pole_test.py` from this directory. The program regenerates the
exception lists, constructs and checks the projected ranks and tests the
resulting linear systems. [Checker](pole_test.py) · [Run output](pole-test.txt)
