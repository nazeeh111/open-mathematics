# Irving–Leather maxima at powers of two

**Partial result, 2 December 2026.** For complete strict preferences the unrestricted equality remains open. For every k the maximum **within recursively split Latin schedules** is exactly a_k. At eight people per side this gives 268. The proof permits independent partitions in the four quadrants at every depth and cycles of arbitrary length at the joins. A finite extension permits any eight-person blocks whose transitions are paired exchanges.

[Four-block extremal argument](splice.md) · [Recursive theorem](recursive.md) · [Eight-person block extension](paired-boundary.md) · [Independent review](review.md)

## Exact question and status

Write M(n) for the maximum over all complete strict profiles on n participants per side. The question is M(2^k)=a_k, where a_0=1, a_1=2, and a_(k+2)=3a_(k+1)^2−2a_k^4. Irving and Leather constructed the lower bound. The maxima M(1)=1, M(2)=2 and M(4)=10 are known. The first unresolved power requires either an upper bound of 268 for every order-eight profile or a single profile with at least 269 distinct stable matchings. Larger powers are separate finite targets. An asymptotic exponential bound and a result at a different size each require an additional argument to settle these equalities.

The exact root was rechecked before this investigation. Its R2 lower-bound step was marked solved and its upper-bound step remained open. A search for the exact declaration among upstream pull requests found no proof. The November preprint by Kawarabayashi and coauthors explicitly described the unrestricted maxima for n≥8 as unknown. No universal resolution was identified in the sources checked.

[Formal statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Paper/IrvingLeatherStableMatchings.lean) · [Exact live registry](https://lefttosolve.com/api/problems/IrvingLeather.irving_leather_pow_two) · [Reduction](https://github.com/lefttosolve2/open-math-agents/pull/18320) · [Irving and Leather](https://doi.org/10.1137/0215048) · [Thurber](https://doi.org/10.1016/S0012-365X(01)00194-7) · [Kawarabayashi et al., §1.2](https://arxiv.org/html/2611.06604v1) · [Ghorbani and Mnich, Theorem 1](https://arxiv.org/html/2611.06494v1)

## Computations and verification

| Domain | Result | Replay |
|---|---:|---|
| All order-four profiles, through normalized rotation histories | Maximum 10; 1,859 histories checked against direct enumeration | [Argument and complete witness](size-four.md) |
| Order-eight profiles with at most nine rotations of length two | At most 265 | [Rotation bound](upper.md) |
| All order-eight Latin schedules with only paired transitions | Maximum 268; 24,576 schedules after normalizing the first transition | [Boundary certificate](paired-boundary.md) |
| Order-eight Latin schedules with one length-eight cycle at the middle transition | At most 200 | [Three-transition bound](schedules/middle-cycle.md) |
| Order-eight ordered XOR schedules within two intercalate trades | Maximum 268; 145,668 distinct normalized tables after two successive trades, including returns | [Enumeration](schedules/README.md) |
| Any one man's and one woman's complete rankings replaced in the canonical size-eight profile | Maximum 248 if either ranking changes | [Exact subset optimization](schedules/dual-edit.md) |
| Asynchronous replacements across any two or three consecutive transitions of the canonical size-eight profile | Maximum 268 in all eleven windows | [Complete window search](schedules/window-search.md) |
| Size-32 join of four canonical size-16 blocks | Maximum 104,310,534,400 | [Permutation reduction and numerical replay](schedules/splice-search.md) |

The [order-eight certificate](schedules/best.json) contains both sides' complete rankings and every one of its 268 distinct stable matchings. The [independent checker](schedules/verify.py) enumerates all 40,320 bijections. The count meets the conjectured value.

[Lean 4 verification](lean/README.md) covers the unrestricted equalities at sizes one and two, ten distinct stable matchings at size four, and algebraic and wiring steps of the restricted theorem. The finite size-four upper bound uses a mathematical reduction plus exhaustive Python. The complete recursive extremal argument is written in mathematics. The full upstream all-k declaration remains unproved.

## Where the upper-bound argument stops

The recursive proof controls the number of ways agents in a subset can advance through the schedule. Even a convex combination of canonical boundaries fails to bound every Latin profile on every subset. In the [eight-person example](boundary-obstruction.txt), men 0, 1 and 2 exchange among themselves in each of the first two transitions. Stopping before both, after the first, or after both gives at least three choices on those three men alone. A canonical boundary gives at most two on any triple, under every labeling. The example has 35 stable matchings by [direct enumeration](boundary-obstruction.py). It disproves this proposed intermediate domination property. It leaves the conjectured maximum intact.

A general upper bound must handle profiles outside the recursive structure, including normalized chains of unsynchronized rotations. The order-eight rotation bound still permits profiles with ten or more swaps, and a local search around an attaining profile cannot exclude a distant witness. No claim of priority is made for the restricted results. Codex assisted with the mathematical arguments, code, computations and independent agent review.
