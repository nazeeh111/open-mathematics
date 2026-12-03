# A single unavoidable bad cut for each deletion of Kitamura’s tensor

Fix the measured site in the nine-party tensor. At least one **specific** balanced cut fails for every rank-one measurement vector. The table gives such a partition of the surviving sites. Even arbitrary unitaries acting jointly on the four sites of each indicated half preserve its Schmidt spectrum and cannot repair it. Here sites are numbered from zero. [Parent and amplitude conventions](nine_projection.md)

| Measured site | Cut | Number of independent linear equations certified |
|---|---|---:|
| 0 | 1358 / 2467 | 34 |
| 1 | 0356 / 2478 | 34 |
| 2 | 0678 / 1345 | 34 |
| 3 | 0457 / 1268 | 34 |
| 4 | 0268 / 1357 | 34 |
| 5 | 0278 / 1346 | 35 |
| 6 | 0357 / 1248 | 35 |
| 7 | 0268 / 1345 | 34 |
| 8 | 0357 / 1246 | 35 |

A pure state flat on one side of a balanced cut is flat on both sides. Consequently the vanishing off-diagonal entries of both marginals give necessary linear equations on the measurement effect E. Each selected equation comes from the indicated partition. The identity solves them since tracing the measured site leaves the parent's four-site marginals flat. The [fixed certificate](nine_cut_rows.txt) contains 309 retained equations over all nine choices. Run `python3 -B nine_cut.py` with NumPy. The [verifier](nine_cut.py) forms the actual matrix entries by direct contraction in the sixth cyclotomic integer ring reduced modulo seven, as in the parent test. All the selected rows are independent modulo seven, and therefore also over the complex numbers. In the three 35-row cases their kernel is just the scalars.

For the 34-row cases the complex kernel of the selected rows can be exhibited explicitly. For sites 0 through 4 let H be the projection onto local bit zero, tensored with the trit identity. For site 7 let H exchange the two local bit values with the trit unchanged. The verifier computes the contraction against H directly in the integral basis $1,\exp(\pi i/3)$, counting the sixth-root phase exponents. Both integer coefficients vanish for every retained row. Thus I and H span the two-dimensional complex kernel. Every matrix in it has a trit identity factor and its rank is a multiple of three. This proves the exclusion for arbitrary complex measurement vectors.

There is an independent polynomial check on the modular kernel. For its pencil $aI+bH$, the two-by-two minors are homogeneous quadratics in a,b. Multiplying each by a and by b gives four coefficient columns indexed by $a^3,a^2b,ab^2,b^3$. The verifier finds rank four modulo seven in all six 34-row cases, consistent with the absence of a nonzero rank-one matrix.
