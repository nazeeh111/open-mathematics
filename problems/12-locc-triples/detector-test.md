# Testing an obstruction that would exclude all LOCC rounds

The [all-rank detector bound](detector-bound.md) proves that every pure-ensemble majorization inequality holds for the original ququart triple, for any choice of auxiliary pure states and priors. This note records the detector formulation, a finite auxiliary-dimension bound at each fixed partial-sum index, and the numerical search that preceded the proof.

## The detector inequality

Use coefficient matrices $U_i/\sqrt d$ for the target states in the receiver/sender ordering; their Frobenius inner products give the identity Gram matrix. Attach any auxiliary pure states of coefficient matrices $D_i$ with Frobenius norm one, and form their coherent sum with the corresponding inputs using amplitudes $\sqrt{p_i}$. Write $G_i=\sqrt{p_i}D_i$. Across the two laboratories the resulting coefficient matrix, up to local reorderings, is
$$
 L(G)=\frac{1}{\sqrt d}\sum_i U_i\otimes G_i .
$$
Its squared Frobenius norm is $\sum_i\|G_i\|_F^2$. For a matrix $X$ put $N_r(X)^2=\sum_{j=1}^r s_j(X)^2$, padding the decreasing singular values by zero. Perfect separable discrimination requires
$$
 N_r(L(G))^2\le \sum_i N_r(G_i)^2
$$
for all auxiliary matrices and every $r$. Indeed, refine the separable measurement into rank-one product effects. Each corresponding product bra annihilates every label except the one it can report. Applying these bras to the target factors produces the pure detector ensemble on the auxiliary factors, with the stipulated total probabilities. Pure-to-ensemble majorization for separable operations gives exactly the inequality; rescaling removes the normalization on $G$. In finite dimensions the set of three-label separable POVMs is compact. A strict violation would therefore imply a positive equal-prior error gap against all LOCC protocols, including limiting sequences. [Gheorghiu and Griffiths](https://arxiv.org/abs/0807.2360) · [Yu and Oh, detector construction and asymmetric variant](https://arxiv.org/pdf/1502.01274)

**The largest Schmidt coefficient cannot give that witness.** For $m$ labels, the triangle and Cauchy–Schwarz inequalities give $N_1(L(G))^2\le(m/d)\sum_i N_1(G_i)^2$. This includes arbitrary auxiliary pure states. At $d=4,m=3$ the factor is $3/4$. If all detectors have Schmidt rank at most two, every higher right-hand partial sum is already the total norm squared, so the entire test passes. After an orthogonality-preserving first effect, let $E$ be its trace-one normalization in transposed coordinates. The normalized conditional encodings are $U_i\sqrt E$, and the same first-coefficient estimate now has factor $m\|E\|_{\rm op}$. Every triple admits nontrivial binary effects with both normalized effects sufficiently close to $I/4$ to make this factor strictly less than one: among the 15 real traceless Hermitian directions at most six real orthogonality equations are imposed, and a sufficiently small perturbation in both signs preserves positivity. This excludes a first-coefficient argument against every nontrivial first effect.

## Removing the auxiliary states from the search

For a rectangular matrix $\Omega$ of Frobenius norm one and rank at most $r$, view it as a $d$-by-$d$ block matrix with auxiliary matrices $\Omega_{ab}$ as entries. Put
$$
 C_i(\Omega)=\frac1{\sqrt d}\sum_{a,b}\overline{(U_i)_{ab}}\,\Omega_{ab}.
$$
Then a violation at index $r$ exists **if and only if**
$$
 \sum_i N_r^*(C_i(\Omega))^2>1
$$
for some such $\Omega$, where the star denotes the dual norm. The reason is the singular-value variational formula: $N_r(L(G))$ is the maximum absolute Frobenius inner product with a unit Frobenius matrix of rank at most $r$. For fixed $\Omega$ this inner product pairs the $G_i$ with the $C_i(\Omega)$. Maximizing over $\sum_i N_r(G_i)^2\le1$ gives the square root of the displayed sum by block norm duality.

At $r=1$ the bound $m/d$ is attained. In target and auxiliary dimensions $d$, take $\Omega$ to be the rank-one outer product of two normalized vectorizations of $I_d$. Then $\Omega_{ab}=|a\rangle\langle b|/d$ and $C_i=\bar U_i/(d\sqrt d)$. Each contraction has nuclear norm $1/\sqrt d$, the dual of $N_1$ evaluated on it. Thus the optimal first-partial-sum score is exactly $3/4$ for every four-dimensional triple.

**Auxiliary dimension bound.** Expand the at most $r$ left singular vectors of $\Omega$ in the $d$ target coordinates. Their auxiliary components span a space of dimension at most $dr$. The same bound applies on the right. Every block $\Omega_{ab}$, and hence every contraction $C_i$, is supported between these two common spaces. Compress to them and pad to square dimension $dr$. This retains the rank and Frobenius norm of $\Omega$ and all singular values of every contraction, hence retains the score. Thus at each specified $r$ one can test all auxiliary dimensions using $dr$ on each side. This gives no upper bound on the index $r$ itself.

For singular values $s_1\ge\cdots\ge s_n$, choose $0\le t<r$ such that $s_t\ge c\ge s_{t+1}$, where $c=(\sum_{j>t}s_j)/(r-t)$ and the first upper bound is vacuous at $t=0$. The dual score is $\sum_{j\le t}s_j^2+(r-t)c^2$. In the same singular bases a maximizing matrix has singular values proportional to $\max(s_j,c)$. This is the spectral form of the support norm; the formula follows by singular-value alignment and optimizing the ordered scalar sequence. [Argyriou, Foygel and Srebro](https://arxiv.org/abs/1204.5043) · [McDonald, Pontil and Stamos](https://proceedings.mlr.press/v51/mcdonald16.html)

An exact score of one is readily available at $r\ge d-1$. Choose a singular nonzero linear combination of the first two unitaries using an eigenvalue of their relative unitary. Normalize this combination in Frobenius norm, then tensor it with a rank-one auxiliary matrix of norm one. It is a legal $\Omega$ in the target encoding span tensored with the auxiliary space. Parseval's identity gives sum of squared contraction norms one, and each contraction has rank at most one. Equality has no discriminatory force.

## Reproducible numerical test

Run `python3 search_detectors.py` with NumPy (tested with 2.5.5). Ensemble generation and search initialization have independent fixed seeds. The script verifies orthogonality and unitarity before each test. It alternates exact best-response formulas in floating point: construct maximizing auxiliary matrices from the contractions, then truncate their combined encoding to its first $r$ singular directions. Each pass gives a lower estimate on the maximum. Four random starts are used per tested dimension, with at most 80 passes each. The search includes auxiliary size $dr$ and a smaller size that embeds into it.

The positive control is the two-qubit Bell triple. The ten dimension-four inputs have a fixed traceless diagonal unitary and a rephased zero-diagonal unitary, generated from anticommuting Pauli matrices or imaginary unit quaternions. The ranks tested are 1 through 4. The qubit control reaches 1.5 at rank one. Across the ten dimension-four samples, rank-two scores ranged from 0.9281317107 to 0.9958532659. At ranks three and four the recorded best score was one to ten decimal places, including the explicit equality benchmark. No dimension-four score exceeded one by more than $10^{-8}$. The [analytic bound](detector-bound.md) now supplies a global upper bound of one for every dimension-four triple. The detector inequalities alone leave exact separable and LOCC discrimination open.
