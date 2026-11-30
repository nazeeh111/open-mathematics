# What a separating thirteenth power must look like

Suppose the [characteristic-13 extension](README.md) exists. Let $M$ be its elementary kernel, $V=\operatorname{Mat}_{11}(\mathbf F_{13})$ its matrix base, and $B$ the preimage of $V$. Set $p=13$. For $u\in V$ write $F(u)=a^p$ for any lift $a$. The [coset-norm argument](../../coset-norms.md) gives independence of the lift and $I^{p-1}M=0$, where $I$ is the augmentation ideal of $\mathbf F_p[V]$. In particular $F(u)\in M^V$. By hypothesis $F$ vanishes on singular matrices and is nonzero at some invertible matrix.

**Necessary polynomial and dimension.** In the standard matrix coordinates, $F(u)=\det(u)Q(u)$ for a vector-valued homogeneous quadratic polynomial $Q$. Any such separating extension has $\dim_{\mathbf F_{13}} M\ge 2052$. The lower bound concerns the kernel of this construction only.

## Collection in the base preimage

Use right conjugation $m^a=a^{-1}ma$ on $M$ and $[b,a]=b^{-1}a^{-1}ba$. Let $X,Y$ be the commuting operators induced by $a,b$, lifts of $u,v$. Put $c=[b,a]\in M$. Writing $(ab)^n=a^n b^n c_n$ and collecting gives
$$
 c_1=0,\qquad c_{n+1}=XYc_n+Y(1+Y+\cdots+Y^{n-1})c.
$$
Indeed moving $a$ past $b^n$ contributes $[b^n,a]$, the sum of the first $n$ translates of $c$ by $b$. Iteration at $p$ gives $c_p=Y h_{p-2}(XY,Y,1)c$, where $h_d$ is the sum of all monomials of total degree $d$ in the displayed arguments. In characteristic $p$,
$$
 h_{p-2}(1+x,1+y,1)=h_{p-2}(x,y,0).
$$
In the generating series for the left side, the coefficient of $h_j(x,y,0)$ is $\binom p{j+2}$, by expanding $(1-t)^{-3}(t/(1-t))^j$ at degree $p-2$.

Modulo $I^{p-1}$, replace the initial $Y$ by $1$ and $XY-1$ by $(X-1)+(Y-1)$ in the degree-$p-2$ factor. The augmentation symbol $X-1$ is linear in $u$ modulo $I^2$, so choose a linear representative $D_u$ by fixing a basis of $V$. Similarly define $D_v$. In $B/IM$ the image of $M$ is central, so $\beta(v,u)=[b,a]\bmod IM$ is a well-defined alternating bilinear function. Multiplying by $p-2$ augmentation factors makes its choice of representative immaterial. Expanding $\sum_{i=0}^{p-2}(D_u+D_v)^i D_v^{p-2-i}$ now gives the identity
$$
 F(u+v)-F(u)-F(v)=
 \sum_{j=0}^{p-2}\binom{p-1}{j+1}
 D_u^j D_v^{p-2-j}\,\beta(v,u).
$$
It is valid also when the extension is nonsplit.

Add successive scalar multiples of the matrix units in this formula. Each has zero power by singularity. Each cross term has total degree $p$ and positive degree in each of the two summands, and the new matrix unit uses a coordinate absent from the preceding sum. Thus no individual exponent reaches $p$. This expresses $F$ by a homogeneous polynomial of degree $p$ that is already reduced as a polynomial function over $\mathbf F_p$.

## Divisibility by the determinant over the finite field

Apply any scalar linear functional to $F$ and denote the resulting polynomial by $f$. Setting any row or column to zero kills it. By uniqueness of reduced polynomial functions, each nonzero monomial therefore meets all eleven rows and columns. The total degree in any individual row or column is at most three.

Substitute $u=YZ$ with $Y$ of size $11\times10$ and $Z$ of size $10\times11$. Each entry of $Y$ occurs in only one row of the product and each entry of $Z$ in only one column. Thus $f(YZ)$ has individual degrees at most three. It vanishes on every pair of matrices over $\mathbf F_{13}$, hence is the zero polynomial. It follows that $f$ vanishes on singular matrices even over the algebraic closure, since each factors as $YZ$. The determinant is irreducible and generates a prime ideal, so it divides $f$. The quotient is a homogeneous quadratic over the original field (equivalently use uniqueness and Frobenius descent). Applying this argument to individual output coordinates proves the asserted vector-valued identity.

The same argument gives a general restriction for square matrices of size $r\ge2$ over a prime field $\mathbf F_p$. Assume an elementary abelian kernel, $I^{p-1}M=0$, lift independence, and vanishing of the $p$-th power on singular matrices. The collection identity gives a reduced homogeneous degree-$p$ polynomial. If $r>p$, no monomial can meet every row, so the power is identically zero. Otherwise the individual row and column degrees are at most $p-r+1<p$, so factorization through rectangular matrices proves determinant divisibility exactly as above. Each scalar power function is the determinant times a homogeneous polynomial of degree $p-r$. The numerical layer estimates below specialize to $r=11$, $p=13$.

## Lower bounds on twelve augmentation layers

Choose a scalar functional for which $f=\det\,Q$ is nonzero. There exists a rank-two matrix $C$ with $Q(C)\ne0$. A nonzero reduced quadratic already has a nonzero value on a matrix supported on at most two entries. If that matrix has rank one, add a scalar multiple of a rank-one matrix with independent left and right directions; the resulting quadratic in the scalar is nonzero at zero, so some nonzero scalar also works. Independent changes of row and column coordinates put $C$ in an invertible two-by-two corner. These are linear changes of input to the identity above; they require no action on the extension.

Split the entries of the complementary nine-by-nine block into red entries $R$ and blue entries $S$. Write $A$ for a matrix supported in $R$, $B_0$ for one supported in $S$, and $d_R,d_S$ for their respective numbers of entries. For $k+l=9$ with $k,l>0$, the coefficient of $t^k s^l$ in $f(C+tA+sB_0)$ is the corresponding coefficient of $\det(tA+sB_0)$ on that block, multiplied by the nonzero scalar $\det(C_{2\times2})Q(C)$. Indeed the complementary determinant already has degree nine, so only the constant term of the quadratic contributes. All coefficient comparisons here can also be made as finite-field polynomial functions: at total degree at most thirteen, reduction of a pure thirteenth power cannot change a mixed $t^ks^l$ coefficient.

Let $m_i=\dim I^iM/I^{i+1}M$. The coefficient matrix of this bidegree, indexed by monomials in red variables on one side and blue variables on the other, has rank $r_k$ bounded in two ways:
$$
r_k\le d_S m_{12-l},\qquad r_k\le(d_R+1)m_{l-1}.
$$
To verify these bounds insert $u=C+tA$ and $v=sB_0$ into the collection identity. Pure terms do not contribute. Only $j=12-l$ can supply degree $l$ in $s$. Expand $\beta(B_0,C+tA)$ by the $d_S$ blue coordinates. For each, $D_{C+tA}^j$ applied to its red-dependent coefficient takes values in $I^jM/I^{j+1}M$ before pairing with the blue-dependent functional involving $D_{B_0}^{l-1}$. Terms in $I^{j+1}$ vanish because $j+l-1=11$ and $I^{12}M=0$. Taking the $t^k$ coefficient preserves this factorization of rank at most $d_S m_j$. Alternatively expand the same bilinear expression over the $d_R$ red coordinates and the one constant $C$. Apply $D_{B_0}^{l-1}$ first, then pair with the red-dependent functional. This gives the second bound. The extracted expressions have red degree $k$ and blue degree $l$, both below 13, so evaluation on the field also determines their polynomial coefficient matrices.

The rank $r_k$ is exactly the number of row and column subset pairs $(J,L)$ of size $k$ for which the red entries admit a perfect matching from $J$ to $L$ and the blue entries a perfect matching between the complements. This follows by expanding the determinant as a sum of signed products of these two minors, setting unavailable entries to zero. Each surviving product has rank one. Distinct pairs have disjoint row-column multidegrees on each side, so their ranks add over the given field.

The [minor count](flattening.py) uses circulant red masks, with cyclic column shifts identified, and takes the largest individual lower bound witnessed for each layer. No optimality of these masks is needed. The resulting lower bounds on $m_0,\ldots,m_{11}$ are
$$
(4,35,201,370,298,114,209,381,305,116,18,1).
$$
They sum to 2,052. The [recorded witnesses](flattening.txt) give the mask, exact rank and divisor for every layer. An [independent verifier](verify_flattening.py) enumerates all $9!$ permutation monomials for each recorded mask and recomputes the ranks without using the matching recurrence.

Run from this directory with Python 3:
```sh
python3 -B flattening.py | diff -u flattening.txt -
python3 -B verify_flattening.py
```
