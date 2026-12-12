# Independent replay of the box implication

[The second implementation](replay.cpp) was written by a fresh-context Codex reviewer from the ordered-chart statement alone. It uses the same mathematical hypotheses as Proposition 4.1 of [the paper](../paper.pdf). It partitions a different set of coordinates, constructs incidence by intersecting triples, uses six determinant expansions and implements a different set of linear updates. Its role is an independent check of the finite step.

## Run

From this directory, with a C++17 compiler, run

```sh
mkdir -p ../.build/independent
c++ -std=c++17 -O3 -Wall -Wextra -pedantic replay.cpp -o ../.build/independent/replay
../.build/independent/replay
```

The program writes progress to standard error. The final line on standard output is a success record only if all 16 trees close. A box too narrow to split or reaching depth 270 without a proof is a failure.

Run the [controls](checks.inc) with assertions enabled by substituting the test entry point.

```sh
(sed '/^int main()/,$d' replay.cpp && cat checks.inc) | c++ -std=c++17 -O2 -x c++ - -o ../.build/independent/checks
../.build/independent/checks
```

The controls exercise integer roots, three exact equality inputs, their 216 row, column and transpose choices, both threshold conventions, 12,288 larger enclosures of feasible points, and 100,000 signed dyadic matrices. They were also run with Clang's undefined-behavior sanitizer.

## Recorded result

The [sixteen cumulative counts and final line](outcome.txt) come from a complete run on 12 December 2026. The computation closed 107,022,337 leaves by exclusion and 18,153 by containment. The largest depth was 168. Each tree had an odd number of nodes and the overall check gave

$$
2(107022337+18153)-16=214080964.
$$

The reviewer wrote the implementation before a server interruption. The lead rebuilt the unchanged sources, repeated the controls and ran all 16 cases from the start. No result from the interrupted run is needed.

## What is covered

Denote the signed minors by $p$ in the order $1,X,\det X,\operatorname{cof} X$, with both blocks read row by row. This search stores closed bounds on $q_i=p_i^2$ at scale $S=2^{30}$. It begins with $q_0=1$, $q_1\ge\lfloor1369S/2500\rfloor/S$ and all remaining coordinates between zero and one. This includes the lower bound $x_{11}\ge 37/50$. The prescribed order of the nonnegative entries in the first row and first column survives squaring.

The only signs to choose are those of $x_{22},x_{23},x_{32},x_{33}$. The four bits of the tree number select their negative signs in this order, starting with the low bit. Both choices include zero. Subdivision cuts the widest squared entry interval in half and keeps the common endpoint in both children.

For a squared interval with integer endpoints $l,h$, the nonnegative magnitude interval has integer endpoints $\lfloor\sqrt{Sl}\rfloor,\lceil\sqrt{Sh}\rceil$ at scale $S$. The code starts Newton iteration for $\sqrt n$ at $S$, with $0\le n\le S^2$. For $n>1$ the integer update is $\lfloor(x+\lfloor n/x\rfloor)/2\rfloor$. It is at least $\lfloor\sqrt n\rfloor$ by the arithmetic–geometric mean inequality and strictly smaller than $x$ when $x>\sqrt n$. The cases zero and one return directly.

Signed products use all four endpoint combinations. Intersections with $[-1,1]$ use the bounds on every minor. Every cofactor formula, followed by every row and column expansion of the determinant, gives a necessary interval. Products before rounding have magnitude at most $S^2$, differences at most $2S^2$ and expansions at most $3S^2$. The rounding adjustment is at most $S-1$. These bounds and the linear estimates below fit in signed 64-bit integers.

## Why the cuts are valid

For a fixed label $i$ write $x=q_i$, $c=q_{i^c}$ and let $A$ and $B$ be the sums at distances one and two. Membership of the underlying triples is encoded by six-bit integers. Write a lower or upper interval endpoint with a subscript $l$ or $u$. Work in the common numerator units. The slacks are

$$
d=25A_u-5B_l+c_u-125x_l,\qquad
e=A_u-10x_l,\qquad f=B_u-25x_l.
$$

* The first alternative requires $d\ge0$. It bounds $x-x_l$, $A_u-A$, $B-B_l$ and $c_u-c$ by $d/125,d/25,d/5,d$, respectively.
* The second alternative requires $e,f\ge0$. It bounds $x-x_l$ by $\min(e/10,f/25)$ and the displacements $A_u-A$ and $B_u-B$ by $e,f$.

Each endpoint displacement of a sum bounds the corresponding displacement of any one summand because all individual displacements have the same sign. Where both alternatives survive, the code takes the weaker of two valid bounds. It applies a one-sided restriction unique to one alternative only when the other has failed. Displacement bounds are rounded upward. The linear cuts use at most $400S+125$ in magnitude. The separate threshold tests use at most $160000S<2^{48}$.

After three rounds of these updates, a surviving box closes if every coordinate is either strictly above $9/25$ on the squared scale or at most $1/160000$, and the large positions form one of the 28 allowed masks. This is precisely the strict and inclusive test in the paper. The sixteen full binary trees must satisfy $\mathrm{nodes}=2\,\mathrm{leaves}-16$.
