# Exact completion ceiling for the alternative binary-code seed

A fixed alternative seven-quhex seed extends to a two-dimensional pure distance-four code. Its error-orthogonal complement contains no two-dimensional pure distance-four code. Thus the sharp ceiling for a code containing this seed is two, even when the other codewords are arbitrary states.

The binary stabilizer generators, in the packing \(x+(z\ll7)\), are \(843,2213,6034,3353,425,6387\). The logical \(Z,X\) representatives are \(7160,11948\). The first ternary graph is class zero and placement zero of `seed_inputs.txt`, reordered by \(1,2,6,3,4,5,0\) with zero-based indices. The second branch has graph character \(c=1004\) in little-endian base three. The [independent pair verifier](alt_seed_verify.py) constructs the second codeword by the binary Pauli \(X^{43}\) and the ternary graph phase translate \(Z^{1104}\).

## Three-site error span

Write \(v_{\beta,t}\) for the orthonormal binary syndrome and graph dictionary, where \(\beta\) consists of the six stabilizer syndromes and the logical-\(Z\) syndrome, the latter occupying bit six. A Pauli error on the seed has two nonzero components, at \((\beta,t)\) and \((\beta\mathbin{\mathrm{xor}}64,t+c)\). Here \(t=z-\Gamma x\) for the ternary \(X^xZ^z\) part. The phase ratio of the components, up to the seed's common branch phase, has exponent \(3\langle E,X_L\rangle-2c\cdot x\) in sixth roots of unity. The orthogonality equations decompose into six-cycles of this vertex permutation.

Two different phase ratios at the same edge force both endpoint variables to vanish. A chain of nonzero edges propagates a vanishing value. A path with one phase per edge leaves one free variable, and a complete cycle can leave one only when the product of its phase ratios is one. The [exact enumeration](seed_closure.cpp) gives dimension \(279932\) for the error span in dimension \(279936\). The four free components are isolated dictionary vectors, in this order:
\[
(\beta,t)=(67,1104),\quad(3,2099),\quad(67,2172),\quad(3,179).
\]
The same enumeration checks that all weight-at-most-three nonidentity Paulis have zero expectation in the initial seed. The replay uses branch phase \(1\), as in the independent pair verifier.

## Compressed local errors in the four-dimensional complement

Call the four-dimensional complement \(H\). The local Pauli errors compressed to \(H\) contain the diagonal logical \(Z\) parity up to sign or a scalar phase. Its two eigenspaces are the two dictionary groups of dimension two at \(\beta=67,3\). Every nonzero off-diagonal transition pattern is either \(0\to2,\ 1\to3\) or its reverse. For each direction, all six relative phases occur. The two matrix units in each pattern can therefore be isolated by linear combinations of errors.

Let \(J:C'\to H\) be the inclusion of any further code subspace and let \(P_+,P_-\) be the two parity projections. Correctability of the diagonal parity error implies \(J^\dagger P_+J=J^\dagger P_-J=I/2\). Thus both projected inclusions are injective and \(\dim C'\le2\). If \(\dim C'=2\), either projected inclusion is invertible onto its group. A nonzero matrix unit supported within that group then has nonzero compression to \(C'\), contrary to error detection. Thus \(\dim C'\le1\). A balanced superposition taking one dictionary vector from each parity group gives one admissible conditional state since its expectation vanishes on each listed nonidentity compression.

## General completion criterion at dimension five

For any pure seven-site \(((7,K,4))_d\) code projector \(P\), let \(A\) run over triples and define
\[
Q_A=I_A\otimes\left(I_{A^c}-d^3\operatorname{Tr}_A P\right).
\]
Purity and correctability imply that \(d^3\operatorname{Tr}_A P\) is the projector onto the \(Kd^3\)-dimensional support of the complementary codeword Schmidt vectors. The error-orthogonal space is \(\bigcap_A\operatorname{ran}Q_A\). An extra normalized vector in it must itself be three-uniform to extend the pure code. If \(K=d-1\), the extra vector would have uniquely prescribed complementary marginals \((I-d^3\operatorname{Tr}_A P)/d^3\). These marginals have compatible mixed reductions on all intersections. This observation leaves open whether every such five-dimensional code at \(d=6\) admits a completion.

For distinct triples \(A,B\), their missing-support projectors obey \(\operatorname{Tr}(Q_AQ_B)=d^7(1-K/d)^2\). Expanding the product reduces the cross term to \(d^{|A\cap B|}\operatorname{Tr}[(\operatorname{Tr}_{A\cup B}P)^2]=K^2/d\) before its factor \(d^6\). The reduced subset \((A\cup B)^c\) has size at most three and is mixed. The overlap identity concerns pairs of projectors, while completion concerns their joint intersection and its vectors' marginals.

## Replay

```sh
c++ -O3 -std=c++17 seed_closure.cpp -o /tmp/ame25-seed-closure
/tmp/ame25-seed-closure seed_inputs.txt
python3 -B alt_seed_verify.py
```

The isolated labels, exhaustive compressed transition masks, and nullity are asserted by the closure checker. The input digest for `seed_inputs.txt` is `eb5b266a1fd220333c66325b4a9998ae2833b7a6ab4bb4626b40c3cd3d3bb097`.
