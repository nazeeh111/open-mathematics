# Agreement masks with a repeated block

For any binary Golay pair of length eight times an odd integer, an agreement mask of period eight must, up to complementation, repeat **one of three regular blocks**. Their hexadecimal encodings, with the least significant bit at position zero, are `0x0f`, `0x33` and `0x55`. In particular the pattern with occupied residues 0, 3, 5 and 6 modulo eight is impossible at every odd repetition count. The [earlier compression argument](../period-eight.md) gave a descent for that pattern. A general finite-dimensional test decides the parity condition for a fixed block at every odd repetition count.

Let the length be $wp$ and the agreement mask consist of $p$ copies of $h$, a binary block of width $w$. Assume $p$ is positive and odd. The binary mirror condition makes $w$ even, gives $h$ weight $w/2$, and pairs each $i$ with $w-1-i$ in the opposite class. Write $S=hE$, where $E=1+z^w+\cdots+z^{(p-1)w}$. Work over $\mathbb F_2$ with reversal padded to the stated width. The [two half-splits](../paper.pdf) give a partition $U,V$ of the support of $S$ satisfying
$$UU^*+VV^*=(wp/2\bmod2)z^{wp-1}.$$
Thus the positive-lag parity constraints are exactly the existence of $U$ supported on $S$ with $V=S+U$ and this identity. Signed autocorrelations may impose additional restrictions.

If $w=2\pmod4$ and $p>1$, no pair is possible. The left-hand side equals $US^*+SU^*+SS^*$ and is divisible by $E$, whereas the right-hand side is a monomial and $E$ is a nonconstant polynomial with constant coefficient one. Now suppose $4\mid w$. Cancelling $E$ gives
$$Uh^*+hU^*+hh^*E=0.$$
Write $U=\sum_{j=0}^{p-1}z^{wj}u_j$, where each $u_j$ is supported on $h$. With $p=2m+1$ the residual is $\sum_j z^{wj}B_j$, where
$$ B_j=u_jh^*+hu_{p-1-j}^*+hh^*.$$
Stars on individual blocks use width $w$. Each $B_j$ has width $2w-1$ and its padded reversal is $B_{p-1-j}$. The whole residual is reciprocal in width $(p+1)w-1$. It vanishes precisely when its coefficients through the middle position $(m+1)w-1$ vanish. This checks the low $w$ bits of each block $j=0,\ldots,m$ after adding the high $w-1$ bits of the previous block, initially zero.

For the first $m$ blocks, both $u_j$ and $u_{p-1-j}$ may be chosen freely on $h$. Replacing $u_j$ by $u_j+h$ absorbs the constant $hh^*$, so the attainable pairs $(\operatorname{lo} B_j,\operatorname{hi} B_j)$ form a linear relation $L$ containing $(0,0)$. From $R_0=\{0\}$ form
$$ R_{j+1}=\{b:\ \exists a\in R_j,\ (a,b)\in L\}.$$
Induction identifies $R_j$ with the attainable incoming carries at block $j$. These subspaces increase, since $R_0\subseteq R_1$ and image under a relation preserves inclusion. Each strict increase raises dimension. The spaces stabilize after at most $w-1$ increases. To end at the middle block one must have $u_m=u_{p-1-m}$. Its allowed low blocks form the affine space $C=\{\operatorname{lo}(uh^*+hu^*+hh^*): u\subseteq h\}$. Thus precisely the odd repetition counts $p=2m+1$ with $R_m\cap C\ne\varnothing$ pass the parity test. This set is empty or consists of all odd integers at least a first value bounded by $2w-1$.

The [standard-library Python implementation](periodic_supports.py) takes images, intersections and affine membership by binary Gaussian elimination. At width eight the stable-space dimensions for the masks below can also be recovered by explicitly listing at most sixteen subsets of each block.

| Normalized width-eight mask | First passing odd repeat |
| --- | --- |
| 0x0f, 0x33, 0x55 | 1 |
| 0x17, 0x2b, 0x4d, 0x69, 0x71 | none |

All 128 normalized blocks at width sixteen were tested. Exactly 24 pass, each from repetition count one. At width twelve, 14 of 32 pass at one and two further masks first pass at three. These latter masks show why the closure under transitions matters. Reproduce the counts and independently compare every classified block with the original lag equations through $2w+3$ by running `python3 periodic_supports.py --direct 4 8 12 16` from this directory. This uniform block classification is a parity result; it does not settle the unrestricted length conjecture.

The same elimination through width 32 gives the following aggregate counts. The independent lag check was repeated on one representative of each attained threshold, including its predecessor. Run `python3 periodic_supports.py --spot 20 24 28 32` for the full mask lists.

| Width | Normalized masks | Ever pass at an odd repeat | Never pass at an odd repeat | Largest first passing repeat |
| ---: | ---: | ---: | ---: | ---: |
| 20 | 512 | 86 | 426 | 7 |
| 24 | 2,048 | 192 | 1,856 | 9 |
| 28 | 8,192 | 321 | 7,871 | 15 |
| 32 | 32,768 | 699 | 32,069 | 13 |
