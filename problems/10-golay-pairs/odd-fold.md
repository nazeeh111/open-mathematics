# A third-order binary lift for lengths twice an odd number

Let n=2p, where p≥3 is odd. The reduction does not require p to be prime. Use the two full-width agreement selectors S,T of the [finite-exclusion paper](paper.pdf): S comes from (X,Y), T from (X,reverse(Y)), and V=S∩T is coefficientwise intersection. Write J=1+z+⋯+z^(2p−1), H=1+z+⋯+z^(p−1), K=1+z^p, and h=z^(2p−1). Thus J=KH and K=(1+z)H. All products below are ordinary polynomial products over the two-element field unless a different operation is indicated.

## Fold and inverse

The signed sparse pair in the proof of Lemma 2 has central norm p. Reducing it modulo two now gives **ST=JV+h**. Therefore S must be a unit modulo J, since S(0)=1 after normalization and z is coprime to J. Negating Y complements S; exchanging X,Y fixes S and complements T. We may fix both constant bits to 1. The normalized selector T is uniquely determined by S: reduce h/S modulo J, then add J if needed to set its constant bit. Conversely a computed candidate must still pass the full polynomial equation and the subsequent integer signs test.

The fold D=S mod K is obtained by XOR of the two p-bit halves. It is palindromic with central bit 1, by the length-2p mirror condition. Conversely all such D can occur for mirror selectors before the remaining correlation constraints. There are 2^((p−1)/2) possibilities. E=T mod K satisfies DE=z^(p−1) mod K. Invertibility of S modulo J is constant on a fold: K and J have the same distinct irreducible factors, and the residue of S modulo each of them is fixed by D.

For each nonsingular D, choose an initial mirror selector S₀ with constant bit 1 and fold D. Compute T₀ by inversion modulo J as above. This inverse is itself a mirror selector. Indeed full-width reversal takes S₀ to S₀+J, and, reversing the product on 4p−1 coefficient positions, fixes the monomial h. The congruence S₀T₀≡h modulo the reciprocal polynomial J therefore implies T₀*=T₀ modulo J. The two degree-bounded possibilities are T₀*=T₀ and T₀*=T₀+J. Its weight is odd by evaluation at 1, which excludes a palindrome of even width.

The [antipodal asymmetry theorem](antipodal-asymmetry.md) excludes the fixed fold of the inverse map at every odd half-length greater than one, directly from the ordinary identity. Archived searches below retain their original fold ranges.

## Affinity modulo the cube

All other normalized mirror selectors of fold D are S₀+Ka, where a is palindromic in p positions with constant bit zero. The space of a has dimension (p−1)/2. Write the corresponding normalized inverse as T₀+Kb. Since J divides K², expansion of the inverse gives
```math
 Kb\equiv (T_0/S_0) K a\pmod J.
```
The change in the normalized representative is linear in a. Indeed division with remainder is linear and fixing the constant bit adds a linear correction to the difference. The difference has zero residue modulo K, and b is a p-bit palindrome because both full selectors satisfy the mirror condition. In particular b≡Ma modulo H for M=T₀/S₀ modulo H.

Put F(S,T)=ST+J(S∩T)+h. The map a↦F(S₀+Ka,T₀+Kb) modulo K³ is affine over the two-element field. To prove this, take any two variations (a,b),(c,d). Their second difference in F is
```math
 K^2\left(ad+cb+H\big((a\cap d)+(c\cap b)\big)\right).
```
Here the intersection term follows because Ka repeats the p-bit word a in each half. The bracket vanishes modulo H, using b≡Ma and d≡Mc. It also vanishes at z=1: a p-bit palindrome has weight parity equal to its central bit, as does the intersection of two such palindromes. Each product and its corresponding intersection thus contribute the same bit. Since H(1)=1, H and z+1 are coprime. The bracket is divisible by K. This proves affinity, including for composite odd p.

## Exhaustive search contract

For each fold, evaluate the cubic remainder at the base selector and at its single-basis variations. Gaussian elimination now gives *all* solutions to F≡0 modulo K³ with this fold. Enumerate the resulting affine kernel and test F=0 in the ordinary polynomial ring. For each survivor, lift U=S minus V and V=S∩T to integer signs, using the exact positive-lag checks described in the paper. Although the number of folds is fixed, the last kernel dimension and the number of sign assignments are data-dependent. An incomplete fold interval or an interrupted sign test leaves the length undecided.

[folded_lift.py](folded_lift.py) is the polynomial reference implementation. The following checks compare complete parity-survivor sets against a separate full-selector search at small lengths.

```sh
python3 folded_lift.py 5 --direct-check
python3 folded_lift.py 13 --direct-check
```

## Length 106

Both compiled programs processed the whole interval of 67,108,864 seeds, with one nonunit, 26,155,699 inconsistent systems and 40,953,164 consistent systems. The latter yielded 67,090,408 assignments. The full polynomial equality rejected 67,090,306 of them. The 102 normalized survivors consist of 94 sign-parity contradictions and eight solvable sign-parity systems. The latter have dimensions 2 (four cases), 18 (two), and 24 (two). Every exact sign test failed.

The first implementation uses block polynomial products and a compressed remainder. The second uses cyclic arithmetic and a separate elimination implementation. The canonical survivor file uses a decimal fold seed and two lowercase hexadecimal, low-bit-first masks, tab separated. Its SHA-256 is `f611dc5766411d53299a25ea7a304a758634dfa1da6a8ff69b5ac3d5c731a6c6`. Both sign programs check the surviving partitions. The Python program can solve the character equations directly, and the C++ program enumerates all signs after parity elimination.

Run the following from the problem folder. The C++ implementations support a portable carryless product. On an ARM64 system with crypto instructions, adding `-march=armv8-a+crypto` to the first two compilation commands selects hardware polynomial multiplication. The two searches split into disjoint half-open ranges if shorter jobs are desired. Keep filenames starting with the numeric beginning of the range. The audit verifies full coverage, checks aggregate counts and compares the entire sorted survivor lists.

```sh
mkdir -p .fold-run/replay-product .fold-run/replay-cyclic
c++ -O3 -std=c++17 fold_search.cpp -o .fold-run/fold_search
c++ -O3 -std=c++17 folded_cyclic.cpp -o .fold-run/folded_cyclic
.fold-run/fold_search 53 0 67108864 --emit > .fold-run/replay-product/0-67108864.jsonl
.fold-run/folded_cyclic 53 0 67108864 --emit > .fold-run/replay-cyclic/0-67108864.log
python3 audit_folds.py 53 --product .fold-run/replay-product --cyclic .fold-run/replay-cyclic > .fold-run/replayed.tsv
cmp .fold-run/replayed.tsv certificates/106-selectors.tsv
python3 fold_signs.py --self-test
python3 fold_signs.py 53 --walsh < certificates/106-selectors.tsv
c++ -O3 -std=c++17 check4p.cpp -o .fold-run/check_signs
.fold-run/check_signs --signs 106 30 < certificates/106-selectors.tsv
(cd lean && lean -o Golay.olean Golay.lean && LEAN_PATH=. lean -DwarningAsError=true Mirror.lean)
(cd lean && LEAN_PATH=. lean -o Mirror.olean Mirror.lean && lean -o SelectorIdentity.olean SelectorIdentity.lean && LEAN_PATH=. lean -DwarningAsError=true FromGolay.lean)
(cd lean && lean -DwarningAsError=true OddFold.lean)
```

The reference implementation was compared with direct enumeration of full selectors at small prime and composite half-lengths, including 5, 9, 13 and 15. At full lengths 58, 74 and 82, the method found respectively 64, 86 and 76 parity-feasible pairs; all three sign searches recovered the published exclusions. These controls interpret autocorrelations without wraparound.

## Length 122 and reciprocal folds

There are 1,073,741,824 fold seeds. The raw ordinary-product search processed every one. The cyclic search used the involution exchanging S and T. For a unit fold D, its partner has fold E equal to h/D modulo K. The only fixed unit fold has just the central bit set, since K is squarefree and squaring is injective. When D and E differ the cyclic program evaluates the smaller folded bit mask and emits both normalized orientations. There is one nonunit, one fixed fold (its cubic system is inconsistent), and 536,870,911 two-element orbits. Raw and expanded orbit totals agree at all stages.

The raw run had 418,422,151 inconsistent cubic systems, 655,319,672 consistent systems, and 1,073,718,420 full-selector assignments. Ordinary polynomial multiplication rejected 1,073,718,286 assignments. The two implementations agree on each of the 134 remaining pairs. Of these, 128 fail sign parity. The other six fail direct sign enumeration at normalized dimensions 2, 2, 21, 21, 28 and 28. The independent character solver rejects all 134. [Canonical list](certificates/122-selectors.tsv) · [Run summary](certificates/122-run.json)

Using the binaries compiled above, the complete ranges can be replayed as follows. The recorded run used 64 contiguous half-open shards of width 16,777,216 for each program. Both layouts give the same sorted TSV. Original length-106 source pins are preserved in [its run manifest](certificates/106-run.json) and [its research revision](https://github.com/nazeeh111/open-mathematics/tree/87eda80dcdbed93cb9ad92ad5873e0aefd7c95b4/problems/10-golay-pairs).

```sh
mkdir -p .fold-run/122-replay-product .fold-run/122-replay-cyclic
.fold-run/fold_search 61 0 1073741824 --emit > .fold-run/122-replay-product/0-1073741824.jsonl
.fold-run/folded_cyclic 61 0 1073741824 --orbits --emit > .fold-run/122-replay-cyclic/0-1073741824.log
python3 audit_folds.py 61 --orbits --product .fold-run/122-replay-product --cyclic .fold-run/122-replay-cyclic > .fold-run/122-replayed.tsv
cmp .fold-run/122-replayed.tsv certificates/122-selectors.tsv
python3 fold_signs.py 61 --walsh < certificates/122-selectors.tsv
.fold-run/check_signs --signs 122 30 < certificates/122-selectors.tsv
```

The length-122 canonical SHA-256 is `03d6fecfe3711b6fcac8729eae243eafa97ca6bb3f6f69846017a994ab2648c0`.

## Counting unit folds at any odd half-length

Let $p>1$ be odd. For every divisor $d>1$ of $p$, let $e_d$ be the least positive integer with $2^{e_d}\equiv1$ or $-1\pmod d$. The exact number of invertible normalized folds is
$$
 \prod_{d\mid p,\ d>1}(2^{e_d}-1)^{\varphi(d)/(2e_d)} .
$$
To see this, divide a fold by $z^{(p-1)/2}$ modulo $1+z^p$. The resulting vector is fixed by inversion and has value one at $z=1$. Conversely every such vector gives a fold: the nonconstant exponents occur in opposite pairs, so the constraint at one prescribes the middle bit. On the primitive $d$-th roots the Frobenius and inversion permutations act on exponents by multiplication by $2$ and $-1$. Their orbit has $2e_d$ elements, and choosing a value on one root determines the values on the orbit. It is an arbitrary element of the field with $2^{e_d}$ elements: when $2^{e_d}=-1$ the inversion equation identifies this Frobenius conjugate with the original value, and when $2^{e_d}=1$ the separate inverse-root orbit is prescribed by the first. Distinct orbits are independent by the Chinese remainder theorem. A unit requires a nonzero value on each, giving the formula. The reciprocal-fold search needs just one representative per pair, with a single fixed unit fold.

At $p=65$, the three nontrivial divisors are 5, 13 and 65, with $e_d=2,6,6$ and orbit counts 1, 1 and 4. This predicts $3\cdot63^5$ units and 1,317,657,667 nonunits in the full space of $2^{32}$ folds.
