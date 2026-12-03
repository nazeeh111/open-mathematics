# Purifications of the 27-word projector

Take the six-site code in [six_words.py](six_words.py) with projector P. Purify $P/27$ on two additional quhexes by an arbitrary isometry, equivalently by choosing 27 Hilbert–Schmidt orthonormal six-by-six matrices $U_i$ as the two-site reference vectors. **Every one of the 35 balanced complementary cut pairs fails** for this specific projector, regardless of the isometry. The 15 cuts with four old sites on one side have purity $1/972$, since the complementary erased pair and 27-dimensional logical reference have flat joint spectrum.

## Spectra of the 20 old triples

For each old triple S let s be the size of the product graph stabilizer supported there. In each of the 27 words the S reduction is the normalized projector onto a common eigenspace of dimension $216/s$. Thus a character occurring n times contributes eigenvalue $ns/(216\cdot27)$ with multiplicity $216/s$. The [exact verifier](six_word_cuts.py) obtains the following spectra, all of full rank. Site labels start at zero.

| Triples | Multiplicities and eigenvalues | Purity |
|---|---|---|
| 015 | 108 of 1/324 and 108 of 1/162 | 5/972 |
| 012, 023, 035, 124, 145, 234, 345 | 108 of 1/243 and 108 of 5/972 | 41/8748 |
| Remaining 12 triples | 216 of 1/216 | 1/216 |

The first eight rows of the 20-cut list with nonflat triple spectrum cannot become flat on adjoining one reference site.

## Exact mixed-cut formula

Index the 27 words by $(i,k)$ with nine representatives i and $k\in\mathbb F_3$ the multiple of the common ternary direction c. In the formulas below a single index can also stand for a full word label. For a Weyl $X^xZ^z$ on S, its action on graph labels is translation by $z-Gx$, up to a phase independent of the starting label times the character evaluated at $-x$. This follows by substitution in the graph-state quadratic phase. Compute this rule separately in the two fields and multiply the phases. For each syndrome difference d in the image of S-supported errors, choose one error producing d. Collect pairs $(i,j)$ of word labels of difference d, subdividing by i's character of the supported stabilizer. These are the groups g returned by the verifier. Write $h_{ij}$ for the phase of the chosen error, dropping its common scalar.

The four-site purity with one reference site and S is exactly
$$
p_{S+1}=\frac{s}{216\cdot27^2}\sum_g
 \left\|\sum_{(i,j)\in g}h_{ij}U_iU_j^*\right\|_F^2 .
$$
Indeed the old Weyls are a trace-orthogonal basis on S. Their partial expectations on the first reference site are the matrices in the formula, divided by 27 before subdivision into stabilizer characters. Summing squares over the s errors of each given difference and using character orthogonality gives the displayed subdivision and factor s. In a perfect cut all terms arising from nonzero differences must vanish. The diagonal groups contribute at least $1/1296$ to the purity by Cauchy–Schwarz whenever the S spectrum is flat.

On S=045 and S=123 there are 216 singleton off-diagonal groups. They comprise exactly the distinct ordered pairs lying in the same size-nine diagonal group of the complementary triple. Perfection would require $U_iU_j^*=0$ for every distinct pair in each such group. This would put nine mutually orthogonal nonzero right supports into dimension six. Quantitatively the sum of squared norms for a group of nine is at least $9^2/6-9=9/2$: put $D_i=U_i^*U_i$, use $\operatorname{Tr}(\sum D_i)^2\ge81/6$, and subtract $\sum\operatorname{Tr}D_i^2\le9$. Across the three groups the formula implies $p_{S+1}\ge1/972$. For maximally entangled flags all $D_i=I/6$, and the exact purity on both these cuts is $17/11664$, exceeding $1/852$.

For each of the other ten flat triples, s=1. Every difference corresponds to a unique supported Weyl, whose shift depends linearly on that difference. For every two distinct representatives i,j and every ternary offset r there is one distinct group of the three pairs $(i,k),(j,k+r)$. Its old phase as a function of k is, up to a common scalar,
$$
\omega^{k(t_j-t_i+br)},\qquad \omega=e^{2\pi i/3}.
$$
Indeed the binary label does not vary with k. For the ternary phase the coefficient of k is the negative dot product of c with the Weyl shift belonging to the difference of ternary representatives plus $rc$. Applying this linear functional to individual representatives gives $t_i$ and applying it to c gives b. Redefine $W_{ik}=\omega^{-t_i k-(b/2)k^2}U_{ik}$ with arithmetic modulo three. Perfection would force $\sum_k W_{ik}W_{j,k+r}^*=0$ for all these differences. The Fourier transform in r then forces $B_{im}B_{jm}^*=0$ for every m, where $B_{im}=\sum_k\omega^{mk}W_{ik}/\sqrt3$. Every B has unit Frobenius norm by orthonormality of the original flags. Again there are nine purported orthogonal right supports in dimension six. By Parseval the summed squared norm over r equals $3\sum_m\|B_{im}B_{jm}^*\|_F^2$. The same trace inequality for each m therefore gives $p_{S+1}\ge1/972$ also for these ten cuts.

## Continuous search

Run `python3 -B six_word_cuts.py` for the spectrum and group identities. With NumPy and SciPy, `OPENBLAS_NUM_THREADS=1 python3 -B six_word_cuts_search.py --steps 400` runs projected conjugate gradients on the entire isometry space from a seed-25 start. The smooth-maximum objective uses the exact group formula as its floating-point evaluation rule, with an initial central finite-difference gradient check. Add `--dense` to verify four initial residuals by explicitly forming physical 1296-by-1296 Gram matrices. The maximum mixed-cut residual $1296p-1$ moved from 1.06882 to 0.77525. This search did not improve the previous $1/852$ purity bound. The analytical lower bounds alone leave open whether another encoder can improve it.
