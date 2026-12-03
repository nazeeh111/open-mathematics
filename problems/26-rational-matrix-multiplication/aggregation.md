# Replacing groups of outer Strassen products

The standard recursive 49-term construction is the tensor product of two
Strassen decompositions. Grouping an index set $S$ of the seven *outer*
products gives a tensor of the form
$$
  \sum_{s\in S}(u_s\otimes v_s\otimes w_s)\boxtimes M_2 ,
$$
where $M_2$ is the $2\times2$ matrix-multiplication tensor and
$\boxtimes$ groups the corresponding factor spaces.

If the three lists of outer vectors restricted to $S$ are each linearly
independent, choosing those vectors as part of three bases identifies the
grouped tensor with a direct sum of $|S|$ copies of $M_2$. The unused
coordinates do not affect rank, since the embedded tensor also projects back
onto those copies. This direct sum is the multiplication tensor of
$A=\prod_{s\in S} M_2(\mathbb Q)$. The Alder–Strassen lower bound
$R(A)\ge 2\dim A-t(A)$, with $t(A)$ the number of maximal two-sided
ideals, gives $8|S|-|S|=7|S|$. Independent inner Strassen decompositions
give the matching upper bound. Thus no such group can save a product.

Run `python3 aggregation_audit.py` to verify the outer Strassen identity
coefficient by coefficient and enumerate the rational rank profiles of its
groups. All 21 pairs, 26 of the 35 triples, and 8 of the 35 quadruples
are simultaneously independent. Each of the nine dependent triples contains
outer product 1, the one whose factors use both diagonal entries. Consequently,
a partition of these seven outer products into groups of size at most three
can have at most one group with any room for compression. To reach 47 by this
route, that one dependent triple would have to use at most 19 products.
Its actual rank is not determined by this test.

## The dependent triples

Every deficient rank profile is a permutation of $(2,3,3)$, and every
pair in each factor list is independent. In the deficient mode, the unique
linear relation therefore has three nonzero coefficients. By permuting modes,
changing bases, and absorbing nonzero scalars into the independent factors,
every dependent triple is equivalent to the same tensor
$$
  T=(e_1\otimes f_1\otimes g_1+e_2\otimes f_2\otimes g_2
   +(e_1+e_2)\otimes f_3\otimes g_3)\boxtimes M_2 .
$$
Cyclic permutation or transposition identifies the corresponding permuted
inner matrix-multiplication tensors with $M_2$.

The rank of $T$ is at least 18. Apply rank substitution in the $f$-mode
to eliminate the four coordinate slices supported on the third $f$-block.
These slices are independent, since $M_2$ is concise. The corresponding
rank lower bound is four plus the rank of a tensor on the first two $f$-blocks
whose slices differ from the original slices by linear combinations of the
eliminated four. All corrections are supported on the third $g$-block.
Projecting that block away leaves a direct sum of two copies of $M_2$,
of rank 14. This bound leaves open whether the rank is at most 19.

See [Alder and Strassen, *On the algorithmic complexity of associative algebras*](https://doi.org/10.1016/0304-3975(81)90070-0)
for the algebra bound, [Pan, *Fast Matrix Multiplication and Symbolic Computation*](https://arxiv.org/abs/1612.05766)
for background on simultaneous multiplication and
[Bernardi et al., *The Hitchhiker Guide to Secant Varieties and Tensor Decomposition*](https://www.mdpi.com/2227-7390/6/12/314)
for rank substitution.

## Finite numerical search

`aggregation_search.py` constructs the 21-term recursive Strassen seed
and checks its integer tensor against the direct definition on all 1,152
entries before fitting. Alternating least squares then updates the three
factors in sequence, with column balancing after each sweep.

| Terms | Starts | Sweeps per start | Minimum absolute Frobenius residual |
| --- | --- | ---: | ---: |
| 19 | All 210 deletion pairs, seed 0, noise 0.02 | 300 | 1.4142135624 |
| 19 | All 210 deletion pairs, seed 1, noise 0.25 | 300 | 1.4142135624 |
| 19 | 16 random Gaussian starts, seed 0 | 1,000 | 1.7323619705 |
| 20 | All 21 single deletions, seed 0, noise 0.25 | 600 | 1.0000000000 |

From the directory containing this note, rerun with a Python interpreter that
has NumPy installed.

```sh
python3 aggregation_search.py
python3 aggregation_search.py --noise 0.25 --seed 1
python3 aggregation_search.py --random-starts 16 --steps 1000
python3 aggregation_search.py --rank 20 --noise 0.25 --steps 600
```

These residuals leave the exact rank question open. The runs did not produce
a candidate close enough to attempt rational reconstruction.
