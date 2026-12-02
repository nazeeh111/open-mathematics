# Independent audit of the length-146 fold calculation

The CRT indexing covers all 68,184,176,641 unit folds. Quotienting by selector swap gives 34,092,088,321 representative indices. This audit checks the reduction, the complete lookup table and bounded native runs. An exhaustive existence conclusion also requires the production run and the integer sign decision for every surviving selector.

## CRT coverage and swap

In $\mathbb F_2[z]/(1+z^{73})$, center the fold as $C=z^{-36}D$. Cyclic inversion of the variable fixes $C$, and its value at one is one because the central coefficient of $D$ is one. Conversely the paired off-center coefficients cancel at one. The eight nontrivial irreducible factors occur in four disjoint reciprocal pairs of degree nine. The audit finds all eight by trial division and tests primality by division through degree four. Their product with $1+z$ equals $1+z^{73}$.

For every one of the 2,044 table entries, the audit removes the construction's rotations and takes the actual residues at all eight factors. Each table has support in its assigned reciprocal pair and is zero at one. Its 511 entries exhaust all nonzero residues at one factor of that pair, with the other fixed by cyclic inversion. The inverse entry inverts both residues. The four supports are disjoint. The all-ones block supplies the value one at the remaining factor. Adding these entries therefore gives exactly one fold per tuple. Exchanging $S,T$ takes $D$ to $z^{72}D^{-1}$ and each balanced digit to its negative. With base 511 and digits $-255,\ldots,255$, every integer from $-(511^4-1)/2$ through $(511^4-1)/2$ has exactly one four-digit expansion. Negation has only index zero fixed. Every expanded hit is verified in both fiber orientations.

## Cubic compression and ordinary restoration

Write $B=z^p$, $K=1+B$, $H=1+\cdots+z^{p-1}$, $J=KH$, and $F=ST+J(S\cap T)+z^{2p-1}$. For each normalized inverse pair $J\mid F$. The two mirror identities give $F$ reciprocal in padded width $4p-1$. Hence $Q=F/K$ is divisible by $H$ and reciprocal in padded width $3p-1$. Reduce $Q$ modulo $1+B^2$, writing the answer as $L+BU$. Reflection $i\mapsto p-2-i\pmod{2p}$ exchanges the final positions of $L,U$ and reverses the first $p-1$ positions within each. Since $L+U$ is divisible by $H$ and has degree below $p$, equal final coefficients imply $L=U$. Consequently $F\bmod K^3=(1+B^2)U$, and the first $p-1$ bits of $U$ are a palindrome.

In fact the last bit of $U$ equals $(p-1)/2\pmod2$. Write $m=(p-1)/2$ and $E=T\bmod K$. At degree $p-1$ the full defect coefficient is $\sum_i S_i(T_{p-1-i}+T_i)=\sum_i S_i(1+E_i)$. The central contribution vanishes, and pairing a position with its reflection gives $\sum_{i<m}(1+D_i)(1+E_i)$. Center the folds to symmetric inverse units $C=z^{-m}D$ and $V=z^{-m}E$. Their integer cyclic convolution has even coefficients away from zero, and opposite indices $j,-j$ give equal coefficients. Thus modulo four its total weight equals its origin coefficient. These are $(1+2\sum_{i=1}^m C_i)(1+2\sum_{i=1}^m V_i)$ and $1+2\sum_{i=1}^m C_iV_i$. The congruence implies the asserted last bit. For $p=73$ the base and all translated right-hand sides have last bit zero, so all cubic constraints live in 36 bits.

The native normalization for $T$ follows from $S^2=D^2\bmod K^2$ and squaring the inverse of $D$ modulo $K$. Arithmetic modulo $K^2$ therefore gives $z^{-1}S(D^{-1})^2$, which reduces to the required $z^{145}/S$ modulo $J$. Adding $J$ when its first bit is zero gives the normalized representative. Each variation of $S$ comes from one of 36 independent palindromic columns, including the central singleton. Elimination tracks a combination of columns for every pivot. Each newly inserted combination contains the current input bit and therefore differs from zero. The free-column combinations form a basis, and Gray enumeration visits every affine solution. Every final hit passes the full product equality over ordinary polynomials.

## Reproduction

The [review program](review146.py) independently recovers the signed radix index from random 36-bit palindromic folds. It computes the partner for every single-variable variation by an ordinary full-width extended Euclidean inverse. It compares complete cubic residues, ranks and consistency, including three multivariable tests in each sampled fiber. The arbitrary-width reference computes the ordinary survivors for both representative and swapped folds. The native output is compared as a list with duplicate detection, with all summary counters and dimensions also checked. The sample includes balanced-radix carries through all four digits, index zero, the final index, and a nonempty control yielding four ordered hits. An empty terminal interval is checked too.

Run the following commands from the length-146 directory.

~~~sh
mkdir -p .run
python3 crt73.py .run/crt73.tsv
c++ -O3 -std=c++17 folded73.cpp -o .run/review146-native
c++ -O2 -std=c++17 -U__ARM_FEATURE_CRYPTO -fsanitize=address,undefined -fno-sanitize-recover=all folded73.cpp -o .run/review146-software
python3 review146.py .run/crt73.tsv .run/review146-native .run/review146-software --random 256
~~~

The [review receipt](review146.json) pins the arithmetic source, table and binaries. The native trace and the portable instrumented run agreed on 293 representative indices, including 585 distinct full fibers with their swaps. They yielded 177 consistent and 116 inconsistent representatives, 312 affine assignments, two full polynomial hits and two additional swaps. The 256 uniformly sampled raw palindromes included one nonunit. At the production width $2^{23}$ the full index set consists of 4,064 full shards and one final shard of 785,409 indices, for 4,065 shards total. The coordinator checks the raw hits, their input folds and their reconstructed signed indices before applying the integer sign tests. The bounded controls do not establish completion of those shards.

The [Metal host](metal/metal146.mm) was also checked for dispatch and readback coverage. It passes a 64-bit batch base to the shader and dispatches exactly the lesser of the configured batch size and the remaining shard width. Before each dispatch it fills every participating output slot with two all-one sentinels, waits for command completion and validates each returned record. A high-dimensional sentinel result requires exhaustive CPU fiber processing. At the production shard width, even $2^{36}$ lifts from every index would total at most $2^{59}$, within the unsigned 64-bit counter. The [GPU archive verifier](metal_archive.py) separately reconciles shader candidates, fallback dimensions and overlapping CPU shards.
