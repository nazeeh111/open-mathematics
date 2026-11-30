# A scoped exclusion for three exceptional lattice stages at length 130

No normalized length-130 disjoint signed pair arises from the following words.
The unrestricted fold search is documented separately in the [length-130 research record](README.md).

Write `R(q)=[[1,-q],[q,1]]`, `D=diag(1,z)`. In peeling order the
product is `D^g[0] R(q[0]) ... D^g[8] R(q[8]) (1,0)^t`.
There are six Hadamards (`q=±1`) and exactly three exceptional parameters.
In order these are `a=±1/2`, `c=±1/5`, `b=±3/4`, with `a,b` having
the same sign, or the same pattern with the endpoint magnitudes exchanged.
The word has `l` exterior Hadamards on the left, `r` on the right,
and `h=0 or 1` Hadamards between each adjacent pair of exceptions,
with `l+r+2h=6`. The right interior Hadamard list is the reversed,
sign-negated left list. The `h+1` gaps between `a,c` are the reverse
of the corresponding gaps between `c,b`. All nine gaps are positive,
including the leading delay, and their sum is 129.

Globally negating all parameters conjugates the product by `diag(1,-1)`.
It sends `(A,B)` to `(A,-B)`, which swaps `X=A+B,Y=A-B` and preserves
all tests. Thus the endpoints may be positive. All 2432 such words were
searched, covering 4864 signed words. Both endpoint magnitude orders
are explicit; no reversal symmetry is assumed.

## Exact modular search

The integer stage numerators have common final denominator 40. For each
modulus `M=1,2,4,...,256`, evaluate the product with `z^M=1`. At residue
`j`, let `c_j` count indices in `[0,129]` congruent to `j mod M`.
Any disjoint signed pair requires integral folded coefficients and
`|A_j|+|B_j|<=c_j`, with `A_j+B_j==c_j mod 2`. These are necessary:
each of the `c_j` positions contributes exactly one signed coordinate.
At modulus 256 they are exact, since each original position is separate.

The independent gap groups have multiplicities one or two. For residues
modulo `M`, replace each zero residue by `M` to obtain the smallest
positive gaps. A positive completion exists precisely when their weighted
sum is at most 129 and congruent to 129 modulo `M`. The leading gap is an
independent multiplicity-one group, so it can absorb every remaining
nonnegative multiple of `M`. In each lift from `M` to `2M`, enumerate all
other lift bits and determine the leading-gap bit from this congruence.
No delay assignment is omitted. Integer arithmetic is safe: at most 512
paths have products of stage-entry magnitudes at most 40, bounding every
intermediate numerator by 20480.

The exhaustive results are:

| Modulus | Gap-lift feasible | Fold tests passed |
| ---: | ---: | ---: |
| 1 | 2432 | 2432 |
| 2 | 270336 | 135168 |
| 4 | 15990784 | 1328000 |
| 8 | 163676160 | 6532064 |
| 16 | 819406848 | 31734488 |
| 32 | 1133006488 | 12353776 |
| 64 | 19137008 | 64 |
| 128 | 64 | 0 |
| 256 | 0 | 0 |

Every branch is excluded by modulus 128, so there are no exact witnesses.
The run took 1601.7 seconds using two workers. Forty independently
computed Fraction-valued full polynomial products agreed with the C++
fold decisions at all nine moduli, including both interior types and
endpoint orders. An independent file audit checked all 38 successful
64-word checkpoints, their source/output hashes and contiguous coverage.

## Reproduce

Run from this folder:

```sh
c++ -O3 -std=c++17 -Wall -Wextra three_exception.cpp -o three_exception.local
./three_exception.local 256 2432 0
```

The final optional argument starts at a word index; the preceding argument
limits the number of words. For example, `256 64 512` replays `[512,576)`.
`--probe h l order signs g0 ...` evaluates one complete gap assignment at
all moduli; `g0...` are the independent groups in order of first appearance.
The 40-probe comparison used random seed 1303. No four-exception search
was launched.

[Compact run record](three_exception-run.json) ·
[Source](three_exception.cpp)

Source SHA-256:
`9cfd18752527172e3cb48535d7304feb16463b40c2cef4d94f80377496025c57`.
The programs are computational evidence; this finite exclusion is not
kernel-verified in Lean.
