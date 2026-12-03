# Split-channel search on the 73-term rectangular seeds

Fixing the square factor, choose rational vectors $u,v$ in six dimensions
with $u^T v=0$, a $4\times6$ matrix $L$, and a $6\times4$ matrix
$R$ with $LR=I$, $Lv=0$, and $u^TR=0$. For arbitrary linear maps
$f$ and $g$ of the indicated sizes, put
$$
F(B)=BL+f(B)u^T,\qquad G(C)=RC+vg(C).
$$
Then $F(B)G(C)=BC$. The three extra terms in the expanded product vanish
by the three orthogonality identities. Each substitution therefore gives
an exact decomposition of the desired trace tensor.

For a factor $M$ on the $B$ side, enforcing
$\langle M,F(B)\rangle=0$ for every $B$ gives sixteen simultaneous
linear equations for $f$, with common coefficient row $M u$. The
$C$-side equations have the same form after transposing factors.
The script fits up to four independent coefficient rows, taking remaining
free coefficients to be zero. It tests seeded random choices and greedy
choices, scoring term deletions modulo 101. The scores guide the search.
Only rationally checked improvements are retained, and every retained
decomposition is checked against all 4,096 target tensor coordinates.

The direction lists include all coordinate axes and all projective
directions occurring in rank-one factors on the corresponding side.
The extended list additionally includes sums and differences of pairs
of coordinate axes. The experiment samples possible fits and does not
bound the number of deletions achievable over the full split-channel family.

Saved JSONs use the square row-major output convention accepted by the
project verifier. The search verifies the trace tensors before transposing
the third factor for output.

## Verified result

The best direct split-channel witnesses used 51 terms from both the
Kauers–Wood scheme archived by Perminov and the Stapleton scheme.
The Perminov serendipitous scheme reached 56 terms. The initial search
covered 170, 209 and 310 orthogonal direction pairs, respectively, with
36 sampled starts per side and direction pair.

The retained `split6-51.json` uses the Kauers–Wood fixture
`seeds/4x4x6-r73-perminov.json`. To replay it, use
`u=(0,0,0,1,0,0)` and `v=(0,1,0,0,0,0)`. Construct `L,R` with
`channels(u,v)`. The zero-based indices passed to `exact` are
`(7,9,29,71)` on the input side and the empty tuple on the trace-output
side, so the output-side correction is zero. The resulting trace tensor
has 51 nonzero terms. Verify the archived square-convention witness with
`python3 ../verify.py split6-51.json --max-terms 51`.

Adding greedy fitting across the same direction pools gave the same
best counts. Testing 450 direction pairs from the expanded coordinate
pool on the Kauers–Wood scheme also stopped at 51. Exact flip sweeps
from the two 51-term restrictions did not improve them. A bounded flip
sweep from the 56-term serendipitous restriction reached 55.
