# Exact rank-five near witness

The pure state is \(N^{-1/2}\sum_a|a\rangle_K\otimes Z|a\rangle\), with \(N=\sum_{j,a}|Z_{ja}|^2=536890537\). The fixed computational-orbit basis of the binary stabilizer eigenspace \(K\) is orthonormal. The rounded columns are normalized together by this scalar. Their first off-diagonal inner product before rescaling is \(151-64i\).

The largest four-site purity is exactly \(5539706842992836/4612023179522373904<1/832<1/800\), attained for site mask 51. The [table](five_near_purities.tsv) gives all 35 unordered cuts. The [coefficient file](five_near_z.bin) begins with eight ASCII bytes FIVEZ1LE, followed by a \(6561\times8\) row-major matrix of signed little-endian 16-bit Gaussian integer pairs, real then imaginary. Qutrit row indices are \(\sum_i t_i3^i\), and column order is the computational-seed order in the [source](five_opt.cpp). SHA-256 is 4548973d1990c907ff0c44f7c7c245a303da3ad959bc6f96c7c229b4659b6ab4. The purity table SHA-256 is b53944421fbcb6d1d2d8342f69d316a91bbfc608aaf0dce3fbfe5c3279eb67e5.

For each cut the [verifier](five_near.cpp) checks the stabilizer basis and its logical Pauli actions. It computes \(M_L=X(L^\mathsf{T}\otimes I)X^\dagger\), as in the continuous search, with signed integer dot products and 128-bit norm sums. Pauli orthogonality gives purity \(\sum_L\|M_L\|_F^2/(16N^2)\). Equivalently, the purity multiplied by 1296 is \(81\sum_L\|M_L\|_F^2/N^2\). An independent dense physical flattening for mask 15 returned the same normalized purity excess, 0.55497595095762, as the rational calculation converted to double.

Build the verifier with Clang C++17 and the macOS Accelerate framework, then pass the included coefficient file followed by the threshold denominator 832. To regenerate the coefficients under the same toolchain, run the optimizer with arguments 25, 60, .15, --rcg, 200, .07, an output filename, and 8192. This rounds the 200-step conjugate-gradient refinement after scaling by 8,192.

All 35 table entries are strictly greater than $1/1296$. The [modular rank certificate](five_ranks.md) verifies full rank on all 35 cuts.
