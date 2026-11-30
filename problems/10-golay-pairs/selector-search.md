# An agreement-pattern reduction for twice-odd lengths

**Scope.** This gives necessary conditions for all binary aperiodic pairs of length 2m with m odd, and an exact decision procedure for any specified agreement pattern. The computations below test a restricted set of patterns. The length conjecture remains open in this investigation.

The later [odd-fold calculation](odd-fold.md) covers every agreement pattern at lengths 106 and 122. The four-change threshold below describes only the earlier search.

## From two binary rows to disjoint signed supports

For a row X write X(z) for its coefficient polynomial, and write X† for X(1/z). The autocorrelation sum of a complementary pair is the constant Laurent polynomial XX†+YY†=4m. Split the rows into P=(X+Y)/2 and Q=(X−Y)/2. P and Q are signed on disjoint supports. Golay's mirror rule says that the agreement set S (the support of P) contains one index from each pair {i,2m−1−i}. Reverse Q within the original length, calling the result R. Now P and R are both signed on S and PP†+RR†=2m. Split again into A=(P+R)/2 and B=(P−R)/2. Their supports partition S, and AA†+BB†=m. Conversely these steps can be reversed for any disjoint signed A,B with this norm and with union S satisfying the mirror rule. The reconstructed rows are binary and their autocorrelations sum to 4m at zero and zero at every other lag. The search checks this last statement directly before emitting a witness.

Negating Y replaces S by its reflection, so the computation fixes 0 in S. The first m membership bits then specify the whole selector. This gives 2^(m−1) normalized patterns. No equivalence under rotating the rows is assumed.

## The parity partition is unique up to exchange

Let S also denote its indicator polynomial over the two-element field. With 0 in S, put L=deg S and write H*=zᴸH(1/z) for any polynomial supported in [0,L]. If U and V are the indicator polynomials of the two signed supports, then U+V=S. Reducing the norm identity modulo two gives

```math
UU^*+VV^*=z^L,\qquad US^*+SU^*+SS^*=z^L.
```

Any common factor of S and S* divides the monomial on the right. Both have constant coefficient 1, so their gcd must be 1. For L>0 the only candidate of degree below L is the remainder of zᴸ(S*)⁻¹ modulo S. The other candidate of degree at most L is its sum with S, which exchanges the two supports. Exactly one of the two excludes the leading position.

For completeness, let U be the remainder, and let D=US*+SU*+SS*+zᴸ. The congruence gives S dividing D. Since D is symmetric in width 2L, its reciprocal shows S* also divides D (z is coprime to S*). Thus SS* divides D. Since deg D≤2L, D is zero or SS*. At z=1, odd weight gives S(1)=1 and D(1)=0. This rules out SS*. Hence the remainder always satisfies the polynomial identity. Its support must still be contained in S, so that U and S+U are disjoint. This coefficient check is necessary and sufficient for an admissible partition **at the parity stage**. For L=0, m=1 and the empty and singleton supports work.

This formulation uses the modulo-two and modulo-four reduction strategy of [Borwein and Ferguson, §§2, 6–7](https://www.norbertwiener.umd.edu/crowds/documents/borwein_ferguson.pdf). It computes a particular support partition using polynomial division. No priority claim is made for this formulation.

## A whole class of excluded supports

In the original width, S+z^(2m−1)S(1/z)=1+z+⋯+z^(2m−1). If the first half is palindromic, exactly one of i and i+m belongs to S for each i<m. Reducing S modulo zᵐ+1 gives Jₘ=1+z+⋯+z^(m−1). For m>1, Jₘ divides both S and its reciprocal, contradicting the gcd condition. This rules out all 2^((m+1)/2) such positioned selectors for every odd m>1, before reflection normalization.

At m=53 these are exactly the gcd failures. Over the two-element field J₁₀₆=(z+1)J₅₃². The factor J₅₃ is irreducible since the order of 2 modulo 53 is 52 (2²⁶≡−1 and 2⁴≠1). Indeed a primitive 53rd root has 52 distinct Frobenius conjugates. Any common factor of S and its trimmed reciprocal divides J₁₀₆ by the mirror identity. Odd weight excludes z+1. Conversely J₅₃ divides S if and only if the residue of S modulo z⁵³+1 is J₅₃: its only other possible multiple of degree less than 53 is zero, ruled out by odd weight. This residue is J₅₃ exactly when every antipodal pair contributes one position. The mirror condition then makes the first half palindromic. Precisely 2²⁷ positioned selectors, or 2²⁶ after normalization, fail this gcd test at 106. The inverse and submask tests still matter for the remaining selectors.

## Separated supports

There is a second obstruction independent of the exhaustive computations. Suppose S splits into a left and right cluster, and the smallest cross-cluster distance exceeds both cluster diameters. The equal-support signed rows P,R above restrict to two polynomial vectors F,G on the respective clusters. Their combined autocorrelation has no nonzero lags. At positive cross-cluster distances only products from one cluster to the other can contribute. Therefore their vector cross-correlation vanishes identically. Their two vector autocorrelations sum to a positive constant.

Over the rational Laurent polynomial ring write F=a(H,K) with H,K coprime. Orthogonality forces G=b(K†,−H†) for a Laurent polynomial b, since every syzygy of the coprime pair H,K is a multiple of (K,−H) in the corresponding swapped equation. Consequently (aa†+bb†)(HH†+KK†) is a nonzero constant. Both factors are units and invariant under z↦1/z, so each is constant. In particular a and b must have the same span (highest minus lowest exponent): otherwise the larger extreme lag in aa†+bb† would have a single nonzero endpoint product. Multiplying a vector by a nonzero scalar polynomial adds the scalar span to the vector support diameter. Reversal and exchange of components preserve that diameter. The two clusters must therefore have equal diameters.

For example, if the first half selects its first k positions and none thereafter, the clusters are [0,k−1] and [m,2m−k−1]. For 1≤k≤⌈m/2⌉ and odd m>1 their cross distances are separated and their diameters differ. No pair can realize any such pattern, at any of these lengths.

## Integer signs and reproduction

Once the supports U,V are fixed, let Eₖ be the set of same-support edges (i,i+k). For signs coded by bits eᵢ, exact cancellation requires exactly |Eₖ|/2 edges with eᵢ≠eᵢ₊ₖ. The parity of that count is a linear equation in the sign bits, obtained by summing the endpoint bits of those edges. Solve all such equations over the two-element field, pinning independent row negations and common alternating negation. Test every remaining assignment by exact integer counts. If the caller's dimension limit interrupts enumeration, the program explicitly returns unknown. The candidate counts below distinguish a sign rejection from an inverse or parity rejection.

Run from this folder with Python 3.10 or later.

```sh
python3 sign_lift.py
python3 golay_support.py 10 4
python3 golay_support.py 26 12
python3 golay_support.py 106 4 --dimension 24
python3 golay_support.py 122 4 --dimension 24
python3 golay_support.py 130 4 --dimension 24
```

The first command compares the integer-sign decision with direct enumeration on every pair of disjoint supports through length six. The two positive controls reconstruct binary witnesses at known lengths and verify all their ordinary lags. The final three commands scan all normalized first halves with at most four changes between adjacent membership bits. All three lengths are outside the known family. At 106 and 122 the prime divisors 53 and 61 are outside the family's prime support. At 130 the odd part would require both factors 10 and 26, whose product already contains two factors of 2.

| Length | Normalized selectors tested | Rejected by polynomial test | Rejected in sign lift | Unresolved in this run |
| ---: | ---: | ---: | ---: | ---: |
| 106 | 294,204 | 294,195 | 9 | 0 |
| 122 | 523,686 | 523,676 | 10 | 0 |
| 130 | 679,121 | 679,109 | 12 | 0 |

Each selector count is the sum of binomial(m−1,j) for j=0 through 4. The one-cut case at 106 leaves only k=40 and 52 after the polynomial test; the sign checks reject both. An independently implemented small-case comparison checked both allowed parity partitions by exhaustive subset enumeration at lengths 2, 6, 10 and 14. Beyond the four-change cutoff, the argument still supplies necessary conditions and a decision procedure for each individual selector. No global bound on the number of changes has been proved.

[GolaySupport.lean](lean/GolaySupport.lean) checks the order 52 calculation modulo 53, the coefficient identity for J₂ₘ, and the folded-bit implication. It uses core Lean 4.19.0 and no problem-specific axioms. Run `lean -DwarningAsError=true GolaySupport.lean` in the lean folder. The Frobenius irreducibility argument, polynomial partition theorem, and search counts are supported by the proofs and programs above. They have not been kernel-verified.
