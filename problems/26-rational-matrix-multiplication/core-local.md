# Replacing twelve summands in the sixteen-term DPS core

Every sum of up to twelve of the sixteen DPS summands identified in the [core study](core_structure.md) has rational tensor rank equal to its number of terms. A one-product saving confined to this core must therefore replace **at least thirteen complete summands**. For arbitrary subsets of the full 48-term seed the corresponding threshold established here is eleven. [Full-seed result](ten-local.md)

The table covers every subset of the indicated size in this one core. Each number in a test column counts the supports still lacking a full-rank lower bound after that test.

| Size | Subsets | Degree one over F3 | Degree one or two over F5 | Degree three over F5 | Isolated-slot substitution |
|---:|---:|---:|---:|---:|---:|
| 11 | 4,368 | 306 | 0 | — | — |
| 12 | 1,820 | 672 | 4 | 4 | 0 |
| 13 | 560 | 560 | 16 | 16 | 16 |
| 14 | 120 | 120 | 24 | 24 | 24 |

The four remaining twelve-slot tensors have dimensions $8 × 8 × 8$. In each, a rational functional in the second mode isolates one original slot. Take a hypothetical representation of length $r$ and choose one term on which that functional is nonzero. In the second mode project along its factor onto the functional's kernel. Independently quotient the first mode by the original isolated slot's first factor. The first operation removes a hypothetical term, and the two operations together give an explicit projected tensor independent of the hypothetical factors. Its rank is at most $r-1$.

The projected degree-two flattenings have ranks 62, 63, 62 and 61 over the field with three elements. A sum of ten simple tensors gives matrix rank at most 60, so each projected tensor needs eleven products. Each original therefore needs twelve. This step proves an exact-rank lower bound even where the tested exterior flattenings of the original tensor stopped one rank short. [Substitution proof and slot lists](deformation/substitute_local.md) · [Higher-degree tests](higher-koszul.md)

For sizes thirteen and fourteen, the 16 and 24 residuals in the last column have no isolated slot in any mode. The respective degree-three ranks, 240 and 258, imply lower bounds of 12 and 13. A one-product saving remains open for each survivor. The [thirteen-slot list](deformation/substitute_local_13.txt) and [fourteen-slot list](deformation/substitute_local_14.txt) give their exact coordinates in the archived seed. Finding a rational shortening of even one listed residual and restoring the complementary unchanged summands would produce a 47-product construction.

Run `python3 core_local.py` from the problem directory to rebuild the inputs and certificates with Python 3 and a C++17 compiler. The [numerical search](residual_fit.py) optionally tests shorter decompositions with joint least squares. Its residuals are observations, and only an exact rational tensor identity would certify a saving.

For each of the sixteen unresolved thirteen-slot sums, a joint least-squares fit tried two perturbed deletions with up to 100 function evaluations each. The smallest relative Frobenius residual was 0.19478020. No fit reached the rational-reconstruction threshold. [Per-support results](residual-fit-13.txt)

```sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1 python3 residual_fit.py baseline48.json 13-core-13-survivors.local.txt --starts 2 --steps 100
```
