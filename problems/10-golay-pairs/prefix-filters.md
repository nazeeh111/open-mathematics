# Unique Gaussian prefix lifts and the quartic case

The homogeneous prefix system is nonsingular in **every degree** over
`Q(i)`. The exact finite supplement below uses this fact to complete
the degree-four case. It launches no length search or raw fold search.

**Checked quartic conclusion.** Suppose binary polynomials `A,B` of a
common length `n>=5` satisfy `AW*=lambda BW` over an odd prime field,
where `deg W=4`, `W` has unit endpoints and `lambda^2=-1`. Such a finite
word exists only at `p=5`; at 5, length-10 Golay pairs give examples.
Consequently a degree-four gcd or quotient in the
[prime-factor reduction](prime-factors.md) forces `p=5`.
Together with [the low-degree supplement](low-degree.md), both degrees
are at least four, and at least five when `p!=5`. This does not classify
higher degrees, all filters at prime five, or all Golay lengths.

## Nonsingularity for arbitrary degree

Set `m=d-1`, normalize `W0=1`, `Wd=sigma*i`, `A0=1`, `B0=sigma`,
and fix the remaining prefix signs through index `m`. In the homogeneous
system the two endpoint coefficients of `W` vanish, so write `W=zR`
with `R` in width `m`. The coefficients of indices `1,...,m` say

`A rev(R) = i B R mod z^m`.

Multiplication by `A` is invertible in truncated power series because
`A0=1`. Let `T` be the lower-triangular real Toeplitz matrix for
multiplication by `B/A`, and let `J` reverse `m` coordinates. Thus

`R = i J T R`.

The matrix `H=JT` is real symmetric: if `t_k` are the truncated quotient
coefficients, its `(u,v)` entry is `t_(m-1-u-v)` when that index is
nonnegative and zero otherwise. A complex solution would satisfy
`||R||^2=i R^dagger H R`. The left side is real nonnegative and the
right side is purely imaginary, because `H` is Hermitian. Hence `R=0`.
Every fixed binary prefix therefore has a unique Gaussian-rational lift.

The original coefficient matrix has Gaussian-integer entries. Its
nonzero determinant may vanish at a finite-field root of minus one.
Those prime cases **cannot** be silently discarded or replaced by the
rational lift. They must be solved directly over the finite field.

## Exact degree-four case lists

There are `2^7=128` prefixes: `sigma` and six signs at indices one
through three. Gaussian elimination over exact Fractions gives 70
distinct normalized lifts. As a cross-check, the same general solver
reproduces all degree-two and degree-three lifts from `low_degree.py`.
The determinant data are:

| Determinant norm | Number of prefixes |
| ---: | ---: |
| 8 | 32 |
| 16 | 32 |
| 32 | 32 |
| 40 | 32 |

The only odd determinant-exception prime is five. Every Gaussian lift
has common integer denominator one, two or five.

For a nonexceptional prime, multiply a lift by its common denominator.
Enumerate all local coefficients of `A(LW)*-i B(LW)`, allowing each
column pair to be either binary or `(0,0)` to cover the boundaries.
The complex injectivity argument in `prime-factors.md` ensures that
at least one coefficient is nonzero. Its Gaussian norm must be
divisible by the prime.

The implementation removes uniform integer content to shrink this
norm list, but **retains every odd prime dividing that content** as a
candidate. This avoids an invalid division at a candidate prime.
The largest retained primitive local norm is 370. Together with the
determinant exception, the complete candidate-prime list is

`5,13,17,29,37,41,53,61,73`.

For each candidate and both roots of minus one, the program solves
all 128 prefix systems over the finite field. At the exceptional prime
five it independently checks every singular system by brute force on
all `5^3` possible interior vectors. The determinant norm is divisible by five in 32 prefixes. For each fixed root, 16 of these systems are singular and inconsistent; the other 16 are nonsingular and have one solution.

## Complete finite languages, without a length cutoff

Each filter uses the recurrence and finite-word automata in
`low_degree.py`: a state remembers the last four binary columns,
zeros are allowed only before the beginning and after the end, and
four zero-padding steps test every final coefficient. There are at
most `1+4+16+64+256=341` reachable states per filter. Exhaustive graph
closure therefore recognizes every finite binary word, regardless
of length. Binomial filters are discarded by the analytic endpoint
argument already proved in `low-degree.md`.

| Prime | Nonbinomial filters per root | Filters accepting a finite word |
| ---: | ---: | ---: |
| 5 | 56 | 8 |
| 13,17,29,37,41,53,61,73 | 68 each | 0 |

At five, all eight accepting filters have shortest word length ten.
The paired-end and independent center-out constructions agree that
all eight also admit a mirrored word of length ten. Their ordinary
binary autocorrelations are checked directly. In particular the
published control `W=(1,3,0,1,2)` is present at root two.

For `W=g`, the rows in the recurrence are `A=Y,B=X*`, not `X,Y`;
for `W=U` they are `A=X,B=Y` with the inverse root. Both choices are
Golay pairs, since a single reversal preserves complementarity.

## Reproduce and scope

Run `python3 prefix_filters.py` with Python 3.10 or later, alongside
`low_degree.py`. It uses only the standard library, prints the finite
prime and determinant lists, every admitted quartic filter, and the
language counts at both roots. It asserts the final candidate set is
exactly `{5}`. The run is small; it has no length cutoff, long-running
case or raw benchmark dependency. These finite computations have not
been kernel-verified in Lean. The general Hankel argument is symbolic;
only degrees two through four have been classified here.
