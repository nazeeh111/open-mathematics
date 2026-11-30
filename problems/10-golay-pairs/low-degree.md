# A finite recurrence supplement for small prime-factor degrees

**Computational theorem.** Let `X,Y` be a binary aperiodic Golay pair and
let `p` be an odd prime dividing its length. Over `F_p`, let `g=gcd(X,Y)`
and `X=gU`. Then both `deg(g)` and `deg(U)` are at least **four**.
The bound is attained by a published length-10 pair at `p=5`.
The finite checks below are exact, but are not Lean/kernel verified.
They do not classify larger degrees or settle the length conjecture.

## Which binary rows occur in the filter equation?

The [prime-factor reduction](prime-factors.md) gives
`Y=lambda*g*U*`, where `lambda^2=-1` and every reciprocal uses its
own degree. It suffices to exclude degrees below four in

`A W* = lambda B W`.

For `W=g`, take `A=Y,B=X*`. These form a Golay pair because a single
row reversal preserves aperiodic autocorrelations. For `W=U`, take
`A=X,B=Y` and replace `lambda` by its inverse. Thus both choices have
binary coefficients, unit endpoints and the binary mirror rule.
The finite checks below are stronger: for their candidate filters,
there is no positive-length binary word even without imposing mirror.

Degree zero is impossible by the constant coefficient equation, since
`lambda` is neither sign. A binomial `W=w0+wd*z^d`, `d>0`, is impossible:
after setting `w0=1`, its endpoints give `wd=sigma*lambda`, and the
coefficient equations are

`lambda*(sigma*A_j-B_j)=-A_(j-d)-sigma*B_(j-d)`.

For `j<d` this forces `B_j=sigma*A_j`. At `j=d` the right side is a
nonzero sign times two, while the left side is in `{0,+2lambda,-2lambda}`.
Those sets do not intersect for odd `p`. Here `d<=n-1`, so `A_d,B_d`
are present signs.

## Finite prime and filter lists for degrees two and three

Scale `W0=1` and simultaneously negate `A,B` to set `A0=1`.
Its top coefficient is `Wd=sigma*lambda`, with `B0=sigma`.
For degree two, the next coefficient yields

`W1 = 0 or ±(lambda-sigma)`.

Discard zero by the binomial argument. Replace `lambda` by `i` to get
four Gaussian-integer lifts. For degree three put
`a1=A1,b1=B1,a2=A2,b2=B2` and `delta=b1-sigma*a1`. The first two
remaining equations give

```
w1 = [ i*(b2-sigma*a2) - (a1-sigma*i)*i*delta ] / (2-i*delta),
w2 = sigma*i*w1+i*delta,
W  = (1,w1,w2,sigma*i).
```

The denominator has norm four or eight and is invertible at every odd
prime. The 32 sign choices give 18 distinct Gaussian-rational lifts,
whose denominators divide two. The program verifies their initial
coefficient equations directly.

For each lift multiply by its common denominator `L` (one or two).
At each coefficient of `A*(LW)*-i*B*(LW)`, every column pair is either
a binary pair or `(0,0)` outside the common width. Enumerating these
local choices, allowing zeros independently as a safe overapproximation,
gives even real and imaginary parts. After division by two the possible
nonzero norms are:

| Degree | Norms | Possible odd primes congruent to one modulo four |
| ---: | --- | --- |
| 2 | 1,2,4,5 | 5 |
| 3 | 1,2,4,5,8,10,16,18,20,26,32,34 | 5,13,17 |

At least one coefficient is nonzero. Otherwise over the complex numbers
`W*/W=iB/A`; along the real axis at one the left side tends to `±1`,
while the right side is purely imaginary wherever defined. If `A` or
`B` vanishes there, equality still cannot have this finite nonzero real
limit. Reduction modulo the Gaussian prime above `p` kills every
coefficient, so `p` divides one of these positive norms. This proves the
finite prime lists, without guessing a prime cutoff.

## Exact finite-word recurrence

For a candidate `W=(w0,...,wd)` over `F_p`, append a column
`c_j=(A_j,B_j)` from the four binary possibilities. The coefficient
condition is

`sum(k=0..d) [ w_(d-k)*A_(j-k)-lambda*w_k*B_(j-k) ] = 0`.

A state remembers the previous `d` columns, newest first. Start with
`d` zero columns; append only full binary columns. A state is accepting
when appending `d` zero columns satisfies all remaining coefficient
equations. The reachable graph is finite, with at most
`1+4+...+4^d` states. Every finite binary solution is exactly a path
from the initial state to an accepting state. Exhaustive graph closure
therefore checks **all lengths**, not a finite length sample.

The verifier examines both roots of minus one at each remaining prime.
There are eight degree-two cases, and 32 degree-three cases at each of
5,13,17. Every case has the initial empty-word state as its only
accepting reachable state. Appending a binary column can never return
to that all-zero state. Thus no positive-length solution exists.

For an independent formulation the source also implements a paired-end
automaton: begin at the initial state and each accepting state; advance
one transition at the left and one backward transition at the right,
requiring opposite products `A_j B_j` for mirrored columns. Meeting
states recognize an even mirrored word. A second center-out fixed-point
construction wraps matching columns around an inner word. The two
constructions agree on every small-degree case and on the positive
control. Minimum lengths are enforced by tracking enough paired steps
for `n>=d+1`.

## Degree-four control and seed measurements

For the length-10 seed `X=++-+-+--++`, `Y=++-+++++--` at `p=5`,

`g=(3,4,0,3,1)`, `U=(2,1,0,0,3,1)`.

Scaling the constant coefficient of `g` to one gives
`W=(1,3,0,1,2)`. The verifier checks `A=Y,B=X*`, `lambda=2` directly.
Both automata accept; the paired-end search finds a length-10 word,
whose binary aperiodic correlations are also checked exactly.
Thus degree **four**, not degree two, is sharp for this uniform bound.

For the other published length-10 seed the gcd/quotient degrees are
again `(4,5)`. For the published length-26 seed at `p=13` they are
`(8,17)`. Reversing one row swaps these degree pairs; simultaneous
negations and alternating negation do not produce a quadratic example.

Run `python3 low_degree.py` with Python 3.10 or later. It uses only the
standard library and finishes the finite case checks without a search
budget, length cutoff, heuristic or raw fold enumeration. The script
prints every excluded filter, its graph size, the exact norm/prime lists
and the positive-control result. No files in `.golay-publish` were edited.
