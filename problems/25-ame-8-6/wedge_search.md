# Real phase tensors on the six skew-Pauli labels

Write each local label as four virtual bits in
\[
 \Omega=\{(x_0,x_1,z_0,z_1)\in\mathbb F_2^4:x_0z_0+x_1z_1=1\}.
\]
For a Boolean phase $f$ on the virtual bits, the normalized projected state has amplitude $6^{-4}(-1)^{f(a)}$ at each $a\in\Omega^8$. A cut is perfect precisely when its real sign flattening is Hadamard.

## Two-site signs fail on every balanced cut

Allow arbitrary one- and two-site Boolean functions on the six labels, even functions of high degree in their virtual bits. On a cut $A\mid B$ discard phases internal to either side, which only multiply rows or columns by signs. The cross sign of a row factors into one length-six sign string for each column site. Assign the row a four-bit signature recording the parity of the minus signs in each string. If two rows have the same signature, their corresponding local strings have even Hamming distance. Each local inner product is therefore nonzero, since orthogonality would require distance three. The full overlap is the product of these four nonzero local overlaps. There are 1,296 rows and at most 16 signatures, so each balanced cut has a nonorthogonal pair.

## Rank and overlap tests for cubic virtual phases

The six skew labels have two ordered representations of every nonzero difference in $\mathbb F_2^4$. Their nonconstant affine character sums are $\pm2$. Therefore every nonzero 16-bit row displacement is realizable on $\Omega^4$, and the sign sum of any affine function on $\Omega^4$ is nonzero.

For a cubic $f$ and a row displacement $\delta$, the quadratic part of the row difference $f(a+\delta,b)+f(a,b)$ depends linearly on $\delta$. Modulo affine restrictions on the column domain, this defines a binary linear map into a space of dimension 100. There are 16 bilinear coefficients for each of the six pairs of column sites, plus one parity bit per site's local quadratic. Indeed, the five independent affine functions on each $\Omega$ span the even-weight functions on its six labels, so parity detects the quotient of an onsite quadratic modulo affine. The inter-site coefficients are independent in that quotient because the local constant and four bit functions are independent.

If this map is not injective, choose a nonzero displacement in its kernel and a corresponding pair of rows. The phase difference is affine on the column domain, giving a nonzero inner product. Apply the same test in both orientations, since a square Hadamard matrix also has orthogonal columns.

Every perfect cut thus requires at least 16 crossing cubic monomials with one virtual row bit and two virtual column bits, and at least 16 with the opposite orientation. A monomial on three distinct physical sites can contribute to at most 30 unordered balanced cuts. One on two distinct sites can contribute to at most 20. So any cubic AME candidate has at least $\lceil 35\cdot32/30\rceil=38$ cubic monomials that cross some physical cut.

For cuts surviving both rank tests, the verifier calculates each row overlap exactly. It expands the four projectors $[x_iz_i=1]$ as $(1-(-1)^{x_i z_i})/2$, with $x_i z_i$ denoting the two-bit dot product. The resulting sum is an average of 16 signed binary quadratic Gauss sums. For any quadratic term $uv$, sum the two bits first using $\sum_{u,v}(-1)^{uv+uL+vM}=2(-1)^{LM}$, where $L,M$ are affine in the remaining bits. This avoids enumerating the 65,536 virtual column labels. Each rejection found by this calculation is cross-checked by summing directly over the 1,296 columns in $\Omega^4$.

A seeded screen used 16 random squarefree cubic polynomials at each density shown, with seed 25 and no additional terms. None of their cuts were perfect.

| Cubic monomials | Candidate cuts | Passed both rank tests | Rejected by exact overlaps |
|---:|---:|---:|---:|
| 32 | 560 | 0 | 0 |
| 48 | 560 | 0 | 0 |
| 64 | 560 | 0 | 0 |
| 128 | 560 | 46 | 46 |
| 256 | 560 | 487 | 487 |
| 512 | 560 | 559 | 559 |

## A degree-four control with eight perfect cuts

Label $\Omega$ by $(b,t)\in\mathbb F_2\times\mathbb F_3$ in increasing virtual-bit order. For a four-site block, form the two coordinate differences of the pairs $(0,1)$ and $(2,3)$, giving $b\in\mathbb F_2^2$ and $t\in\mathbb F_3^2$. Assign the four values of $b$ bijectively to the four lines through the origin in $\mathbb F_3^2$. The local block phase is $b_0b_1+1_{t\in L_b}$.

On a cut splitting both pairs, its flattening is the convolution sign matrix of this function on $\mathbb F_2^2\times\mathbb F_3^2$, up to row and column permutations. At a nonzero ternary frequency, exactly one line contributes, giving binary-ternary Fourier magnitude six. At ternary frequency zero, each line phase sums to three and the remaining binary quadratic sign has Fourier magnitude two. Thus all 36 Fourier magnitudes are six and the matrix is Hadamard. For the cut keeping each pair intact, row labels with the same local difference give repeated rows. The verifier checks the three cuts directly using integer Hamming distances.

The tensor square on eight sites consequently has exactly eight perfect balanced cuts. Such cuts must split each four-site block 2+2 and each within-block pair 1+1, giving $2^4/2=8$ unordered cuts.

To compute the minimum virtual degree, complete the local basis of constant and four bit functions with any odd quadratic. Each local function then has a unique expansion in this filtered basis, of degrees $0,1,1,1,1,2$. In the product basis the sum of the local degrees is a lower bound on the virtual degree, since replacing a local monomial by its basis expansion never increases degree. It is also attainable using the basis polynomials. The four-site control's expansion has maximum degree exactly four, so this construction lifts to a full-support degree-four virtual parent.

[Exact verifier](wedge_search.py).

## Degree obstruction for smaller blocks

The degree-four control is minimal for a four-site real sign tensor with a perfect cut. To see this, dephase an order-$n$ Hadamard by multiplying rows and columns by signs so the first row and column are all plus. Its binary core $M$ has size $n-1$, with ones at the minus signs and with the first row and column omitted. Integer row and column subtraction gives
\[
 |\det M|=n^{n/2}/2^{n-1}.
\]
If $r$ is its rank over $\mathbb F_2$, then $2^{n-1-r}$ divides $\det M$, by lifting binary Gaussian elimination to integer row additions. For $n=36$ this forces $r\ge34$. For $n=216$ it forces $r\ge106$.

A cubic virtual phase on a $k\mid k$ cut gives a dephased binary core of rank at most $8k$. Every surviving cross monomial has degree one on at least one side, so these monomials can be grouped by their linear bit on the row or column side into at most $4k+4k$ outer products. Dephasing only subtracts the value at the reference row and column from each corresponding factor. At $k=2$ or $k=3$ this contradicts the determinant rank bound. A two-site block already fails because real order-six Hadamards are impossible. Therefore products of smaller cubic sign tensors cannot give a perfect eight-site balanced cut. At eight sites the [Smith invariant argument](wedge-hadamard.md) excludes every cubic phase across every balanced cut. It also excludes every physical three-site sign construction.
