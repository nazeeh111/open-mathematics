# Fold search at length 146

## Complete search result

**No binary aperiodic Golay pair exists at length 146.** The complete GPU enumeration visited all 34,092,088,321 reciprocal-fold representatives in 4,065 disjoint shards. The affine equations were inconsistent in 13,285,026,005 cases. The remaining 20,807,062,316 systems produced 34,091,868,583 cubic lifts. After the ordinary-product test, 71 fibers yielded 72 unordered selector pairs. Restoring the swaps gave 144 ordered cases. Sign parity rejected 140 and the modulo-eight test rejected the other 4. All reported positive fibers and their swaps were re-inverted and enumerated with arbitrary-width polynomials. Lean 4 checked the signed-row exclusions in both orientations for every archived mask pair. [Kernel receipt](../certificates/146-kernel-receipt.json)

The separately compiled CPU scan matched all ranks, lift counts and masks on 228 ascending shards (1,912,602,624 orbit indices). Three additional disjoint checks covered 17,562,625 high indices, including both prescribed nonempty control ranges and the last short shard. Every sign status and the complete index coverage were replayed from the packed checkpoint archive. The GPU supplied the full enumeration. [Full receipt](../certificates/146-run.json) · [Ordered selector table](../certificates/146-selectors.tsv) · [Original GPU and CPU records](../certificates/146-checkpoints.tar.gz) · [Lean sign replay](sign-replay.md)

From this directory the portable replay uses the archived input table and Python's arbitrary-width integer arithmetic. It reads the original records and rechecks the certified count and every retained fiber. A fresh exhaustive GPU calculation is separately available from the coordinator.

~~~sh
mkdir -p .run
python3 metal_archive.py ../certificates/146-checkpoints.tar.gz --selectors .run/replayed.tsv --receipt .run/replayed.json
cmp .run/replayed.tsv ../certificates/146-selectors.tsv
cmp .run/replayed.json ../certificates/146-run.json
~~~


A binary aperiodic pair at length $146=2\cdot73$ would give two normalized agreement selectors $S,T$ as in the [odd-fold argument](../odd-fold.md). Write $B=z^{73}$, $K=1+B$, $H=1+\cdots+z^{72}$, $J=KH$, $h=z^{145}$. Normalize both selector constants to one. For a fixed mirror selector $S$ its possible partner is the normalized representative of $h/S$ modulo $J$. The fold $D=S\bmod K$ is a palindrome in width 73 with central bit one. The search tests the ordinary polynomial identity $F=ST+J(S\cap T)+h=0$ and then tests the integer signs of every surviving pair.

## One index for each pair of reciprocal folds

Center a fold by $C=z^{-36}D\pmod K$. Then $C(z^{-1})=C(z)$ and $C(1)=1$. Conversely every such $C$ gives exactly one allowed fold: the inverse-paired coefficients away from the cyclic origin have even total parity, so the origin coefficient equals $C(1)$. Now $2$ has order nine modulo 73, because $2^9=512\equiv1$ while $2^3\not\equiv1$. The 72 nontrivial roots of $K$ thus give eight degree-nine irreducibles. Inverting a root lies outside its Frobenius orbit because that orbit has odd order. There are four reciprocal pairs of irreducibles. Specify $C$ at just one factor of each pair in $\mathbb F_{512}$, reconstruct its reciprocal coordinate using $z\mapsto z^{-1}$, and take independent coordinates across the four pairs. All four coordinates must be nonzero for invertibility. There are $511^4=68,184,176,641$ unit folds and $2^{36}-511^4=535,300,095$ singular folds.

The fold of $T$ is $z^{72}/D$ modulo $K$. In centered coordinates this replaces each component by its inverse. In each field choose a generator checked by enumerating all 511 distinct powers, then write the four components as powers with exponents $a_i\in[-255,255]$. The balanced radix index $j=\sum_{i=0}^3 a_i511^i$ ranges bijectively over the symmetric interval from $-(511^4-1)/2$ to $(511^4-1)/2$, and swapping selectors takes $j$ to $-j$. Hence the full scan needs exactly **34,092,088,321** indices $0\le j<34,092,088,321$. Index zero is fixed. Its affine system has dimension four and none of the 16 lifts satisfies ordinary polynomial equality. All other hits require restoring both selector orientations. Only this swap is used; cyclic Frobenius decimation can change even cubic consistency. For example, the fold with seed 1 has an inconsistent system with kernel dimension one. Squaring the centered fold and undoing the centering gives seed 34,359,738,368 with a consistent dimension-one system. The arbitrary-width reference reproduces both results.

[crt73.py](crt73.py) builds projection idempotents by polynomial division and Bézout inversion, adds the reciprocal image of each, and rotates the result for $D$ and its inverse. One length-511 table per factor suffices. [check73.py](check73.py) also counts units by inclusion–exclusion on the rank of divisibility equations in the 36 free palindrome coefficients.

## Compression of the cubic remainder

The following holds for general odd $p$, with $K=1+z^p$, $B=z^p$, $J=(1+\cdots+z^{p-1})K$. Reversal of both selectors replaces them by $S+J,T+J$, and sends $S\cap T$ to $J+S+T+(S\cap T)$. Expanding shows that $F$ is reciprocal in width $4p-1$. Since $J\mid F$, $Q=F/K$ is reciprocal in padded width $3p-1$ and divisible by $H$. Reduce $Q$ modulo $K^2=1+B^2$ as $L+BU$, where $L,U$ have width $p$. The cyclic reflection of the exponents is $i\mapsto p-2-i\bmod 2p$. It exchanges the two top bits and preserves each block's first $p-1$ bits in reversed order. Also $L+U$ is divisible by $H$, so it is either zero or $H$. The matching top bits force zero. Consequently $F$ is already divisible by $K^2$, and its residue modulo $K^3$ equals $(1+B^2)U$. The first $p-1$ bits of $U$ form a palindrome, and its last bit is free. Just $(p+1)/2=37$ binary coordinates suffice when $p=73$, including for the affine right-hand side.

One of those coordinates is fixed. The top bit of $U$ is $F_{p-1}$ since $F=(1+z^{2p})G$ with $\deg G\le2p-2$ and $U=G\bmod K$. Summing terms of degree $p-1$ in the definition of $F$ gives
$$F_{p-1}=\sum_{i=0}^{p-1}S_i(T_i+T_{p-1-i})
=\sum_{i=0}^{m-1}(1+D_i)(1+E_i),\qquad m=(p-1)/2.$$
Here the center of $1+E_i$ in this coefficientwise expression is zero, and the paired terms use $S_i+S_{p-1-i}=1+D_i$. Write $C=z^{-m}D$ and $Q=z^{-m}E$ modulo $K$. They are centered symmetric binary vectors with $C_0=Q_0=1$ and cyclic product equal to one in the binary field. Take their cyclic convolution over the integers. All noncentral coefficients are even and occur in equal opposite pairs. Its total coefficient sum is therefore congruent modulo four to its central coefficient $1+2\sum_{j=1}^m C_jQ_j$. On the other hand, this total is the product of the two integer weights, congruent to $1+2\sum_{j=1}^m(C_j+Q_j)$ modulo four. Centering merely reorders the half-pairs in the displayed formula, so $F_{p-1}=m\bmod2$. At $p=73$ this is zero and the solver needs only **36 independent binary coordinates**. At $p\equiv3\pmod4$ the fixed nonzero coefficient already excludes the odd-half-length pair.

The affine column calculation starts from $S_0,T_0$ of fold $D,E$. A change of the selector pair is $(Ka,Kb)$ with $a=z^i+z^{p-1-i}$ except for the center, which occurs once. The normalized $b$ is the corresponding cyclic rotation sum of a common multiplier, with a possible full-mask addition. Subtract the base defect, divide by $K$, and reduce modulo $K^2$. The result is
$$S_0 b+T_0a+Kab+H X,\quad
X=(S_0\cap Kb)+(T_0\cap Ka)+K(a\cap b).$$
If $X=X_L+B X_U$, the high block of $HX\bmod K^2$ is the cumulative parity of $X_L+X_U$ plus an all-ones block when $X_L$ has odd weight. For the product $S_0 b$, if $M_i$ is a cyclic rotation of the multiplier, $M_{i+1}=zM_i+K[M_i]_{p-1}$. Thus all products $S_0M_i$ are obtained from the first by one cyclic shift and the possible addition of $KD$. This computes all 36 columns with shared products. The trace control compares every compressed column to a separate full product. Elimination keeps a basis for the entire affine kernel, and ordinary polynomial multiplication tests every resulting selector pair. As a separate characterization, for any cubic survivor $F=K^3L$ the quotient is reciprocal in padded width $p-1$. The lowest $(p-1)/2$ coefficients of $F$ equal those of $L$, determine the other half by reversal, and therefore already decide ordinary equality. The production verifier checks the complete product. The checker validates the full ordinary identity again with arbitrary-width arithmetic for every output.

## Controls, coverage and reproduction

From this directory use Python 3.10+ and a C++17 compiler with unsigned 128-bit integers. The standalone reference exercise at 10 and 26 checks every mirror fold and every affine input, compares the ordinary survivors with direct selector enumeration, and recovers binary pairs. The width-73 control compares ranks and ordinary hits at 137 deterministic and boundary orbit indices with the independent arbitrary-width polynomial reference. It includes four ordered survivors at index 13,193,539,758 after restoring the other orientation.

~~~sh
mkdir -p .run
python3 crt73.py .run/crt73.tsv
c++ -std=c++17 -O3 folded73.cpp -o .run/folded73
python3 check73.py .run/folded73 .run/crt73.tsv
python3 small_controls.py
python3 run73.py .run/smoke --begin 13193539756 --end 13193539762 --width 2 --workers 2
~~~

For a complete fresh or resumed pass, use the command below. The coordinator rebuilds the CRT table and binary and runs the reference checks before scanning. On Apple Silicon it enables hardware carryless multiplication. It checks the source, binary and table digests on resume, enforces one coordinator per output directory, validates the fold ownership of every emitted mask, checks the affine-dimension totals per shard, restores both orientations and solves the sign equations. Shards and receipts are installed atomically. A complete output reconciles contiguous half-open index ranges of width $2^{23}$ with the final endpoint above. The signed rows of any positive case are checked by reconstruction. A bounded smoke test covers its indicated interval only. The complete run has 4,065 planned shards. Completion requires their coverage to sum to 34,092,088,321 and every sign status to be resolved.

~~~sh
python3 -u run73.py .run/full --workers 6
~~~

The [archive auditor](archive73.py) packs the original shard logs and receipts, generated CRT table, final counts and ordered selector list into a deterministic gzip archive. It reads the archive directly, without executing the native binary. It independently checks the unit-field table, interval ownership, per-shard affine dimensions, exact swapped masks, the full ordinary polynomial equality, all sign decisions and the manifest digests. On a completed directory run:

~~~sh
python3 archive73.py .run/full --pack .run/146-checkpoints.tar.gz --require-full
python3 archive73.py .run/146-checkpoints.tar.gz --require-full
~~~

[FoldMiddle.lean](FoldMiddle.lean) verifies the general last-bit formula from the vanishing noncentral coefficients of the centered inverse product. It expands the cyclic product in the symmetric basis $z^i+z^{-i}$ and proves that summing all its noncentral half-coefficients yields $\sum(C_i+Q_i+C_i Q_i)$. The resulting selector coefficient is $(p-1)/2\bmod2$. This module checks the coefficient reduction for arbitrary odd widths; construction of the inverse and exhaustive enumeration are external. The proof uses standard Lean kernel axioms only.

~~~sh
lean -DwarningAsError=true FoldMiddle.lean
~~~

[FoldCubic.lean](FoldCubic.lean) gives a second way to see the automatic double factor. The two coefficients of $JV$ at $k,2p+k$ split the width-$2p$ multiplier $V$ into a prefix and its complementary suffix, so their XOR is independent of $k$. At $k=p-1$ reciprocity makes these coefficients equal. The common XOR is therefore zero. The module proves that the two compressed tests imply the full ordinary polynomial identity, given the bounded inverse-product congruence, reciprocal defect and fixed middle coefficient. [FoldLow.lean](FoldLow.lean) separately proves the low-half test directly from cubic divisibility. To rebuild under the [repository's Lean toolchain](../lean/lean-toolchain), from this directory run:

~~~sh
mkdir -p .run
lean -DwarningAsError=true -o .run/FoldMiddle.olean FoldMiddle.lean
lean -DwarningAsError=true -o .run/FoldLow.olean FoldLow.lean
LEAN_PATH=.run lean -DwarningAsError=true FoldCubic.lean
~~~

## Independent Metal and ordinary-product checks

[review_metal.py](review_metal.py) compiles the Metal kernel body as a Clang two-lane vector program with address and undefined-behavior sanitizers. It retains the unsigned carryless products, 73-bit shifts and wrap, affine equations, output sentinel and Gray lift iteration. It compares 1,024 products against arbitrary-width arithmetic and checks 106 entire fibers, each with both a normal and a deliberately zero maximum kernel dimension. The latter forces the deferred-fiber branch. This comparison checks the arithmetic independently of Metal execution. [Source-pinned receipt](review-metal.json)

[metal_candidates.py](metal_candidates.py) inverts the selector for every basis change with arbitrary-width ordinary polynomial arithmetic in each reported or deferred fiber and its swap. It compares the entire solution set with the native processor, checks every lag condition and obtains sign certificates from the separate kernel-replay generator. [metal_archive.py](metal_archive.py) checks disjoint GPU ranges, all reported dimensions, mandatory deferred indices, emitted masks, sign summaries and source hashes. For each overlapping CPU range, it compares the full dimension histogram, rejection/lift totals and ordered masks. [high_controls.py](high_controls.py) adds three disjoint CPU replications spanning the two known nonempty high-index fibers and the final short shard. All three use the source-pinned CPU binary and table.

~~~sh
python3 review_metal.py metal/fold146.metal .run/full/crt73.tsv
python3 high_controls.py .run/full .run/high-cpu
python3 metal_archive.py .run/metal-full --cpu-dir .run/full --spot .run/high-cpu --cpu-binary .run/full/folded73 --pack .run/146-metal-checkpoints.tar.gz --selectors .run/146-selectors.tsv --receipt .run/146-run.json
~~~

The [affine-lift formalization](affine-verification.md) proves closure of inverse variations, the common multiplier, the cubic second-difference theorem and uniqueness of normalized inverses using the ordinary polynomial ring over the field of two elements.
