# Exact eight-party tensor with all four-site purities below 1/852

The largest of the 70 four-site purities is $7701728378231/6563121561479025$. Every balanced cut has Schmidt rank 1296, and every purity strictly exceeds the AME target $1/1296$. This improves the previous [uniform upper bound of 1/832](five_near.md) for an explicit candidate.

## Coefficients and normalization

Use the [graph G and check matrix H](trit_six.py), put $q(y)=\sum_{i<j}G_{ij}y_i y_j$, and let $\omega=e^{2\pi i/3}$. Write each site as one bit and one trit. The amplitude at bit word x and trit word y is
$$
 \psi(x,y)=\frac{\omega^{q(y)}}{81\sqrt{N}}\sum_{t\in\mathbb F_3^2} z_{x,t}\,\omega^{t^t H y},\qquad N=9001455.
$$
Here the superscript t on a vector means transpose. Read each coefficient as $a+b\omega$ from the [integer table](trit_opt_coefficients.txt), with the first bit most significant and logical index $3t_0+t_1$. Its squared norm is $a^2-ab+b^2$. The sum of these norms is N. Since H has rank two, the nine normalized graph characters are orthonormal, giving exact normalization without assuming that the rounded columns remain an isometry.

## Independent cut certificate

For a cut A,B remove the two internal graph phases by diagonal unitaries and Fourier transform the four column trits. Write r for the row trits and h for the Fourier label. After multiplying by $9\sqrt N$, the flattening has entries
$$
 M_{(r,x_A),(h,x_B)}
 =\sum_{t:\ h=G_{AB}^t r+H_B^t t} z_{x,t}\,\omega^{t^t H_A r}.
$$
This follows by summing the 81 column trit characters. For each r the possible h form one coset of the image of $H_B^t$. Grouping by this coset makes M block diagonal. The [verifier](trit_certificate.py) checks the block sizes and coverage on each cut and computes the exact purity as $\|MM^*\|_F^2/(81N)^2$ over the Eisenstein integers. It verifies $\|M\|_F^2=81N$ on every cut. All Gram entries fit in signed 64-bit integer arithmetic: each block has at most 144 columns, and each entry's two coefficients are bounded by 18 times the maximum input coefficient magnitude, which is below 1000. Final squared norms use arbitrary-precision integers.

For each block, full rank after reduction modulo 1009 or 2017 proves full complex rank. The checked field homomorphism sends $\omega$ to a nontrivial cube root in that field. The 35 tested flattenings and their transposes exhaust all 70 reductions. From this directory run `python3 trit_certificate.py` with NumPy. The test prints all exact fractions, including the minimum $2549736300001/2187707187159675$.

The [optimization](trit_opt.md) supplied the coefficient table. The [polar decomposition search](trit_polar.md) checks an independent formulation of the same restricted equations. Neither optimization is required to replay the physical certificate.

[Lean 4.19](lean/TritCandidate.lean) verifies the dimensions of the input table and the exact coefficient norm N by kernel reduction, with no axioms in the resulting theorem. The physical purity and rank calculations are verified by the integer script above. A [two-copy relaxation](trit_relax.md) of the isometry equations admits exact averaged moments.
