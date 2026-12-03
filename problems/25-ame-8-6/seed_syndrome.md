# Rank-two stabilizer supports of seven-site postselections

A rank-one postselection on any one site of an AME(8,6) has probability
(1/6). Choose a bit–trit identification on each of the seven remaining
sites. The conditional seven-bit state cannot be supported in any
two-dimensional stabilizer eigenspace. This conclusion holds for mixed
conditional bit states.

## Reduction to a syndrome probability

The seven-bit marginal before postselection is four-uniform, and the
conditional seven-bit state is three-uniform. These facts follow by
tracing out unused systems in the maximally mixed four-site marginals.
If the support eigenspace has a stabilizer of weight at most three, its
fixed expectation contradicts conditional three-uniformity.

For a stabilizer eigenspace (K) without such a stabilizer, write (C)
for its rank-six unsigned Pauli subgroup. Translate the syndrome
coordinates so the signs defining (K) give the zero syndrome.
Measuring the six commuting generators in the unconditional seven-bit
state yields a probability distribution (p) on (C^*). The probability
(p(0)) is the overlap with the projector onto (K). It is at least
(1/6) if the conditional state of that outcome is supported in (K),
by positivity of the contributions from the other outcomes.

Four-uniformity forces all nonidentity Pauli expectations of weight at
most four to vanish. In syndrome coordinates these are the moment
equations
$$
\sum_s p(s)(-1)^{x\cdot s}=0
\quad\text{for each nonzero }x\in C\text{ of weight }4.
$$
Whenever (C) contains a three-dimensional subspace whose seven
nonzero words all have weight four, its three independent syndrome bits
are jointly uniform by Fourier inversion. This gives (p(0)\le1/8).
The general clique test uses the same equations. For a family (A)
whose distinct pairwise differences are checks of weight four, the
characters indexed by (A) are orthonormal in (L^2(p)). The expectation
of the square of their sum is (|A|), and its contribution at zero is
(p(0)|A|^2), which gives (p(0)\le1/|A|).

## Exhaustive graph calculation

Extend any six independent commuting Pauli labels by one additional
commuting label to a maximal stabilizer. A local Clifford operation
takes the corresponding stabilizer state to a graph state. The six
generators then define a hyperplane in that graph stabilizer. Local
Clifford operations and site permutations preserve weights and
the syndrome moment problem. [Graph-state normal form and local complementation](https://arxiv.org/abs/quant-ph/0308151).

The enumeration partitions all (2^{21}) labeled seven-vertex simple
graphs into 59 orbits using local complementation at every vertex and
adjacent vertex transpositions. The smallest edge mask represents each
orbit. For each representative, the stabilizer words are
((x,\Gamma x)); their weight is the number of nonzero coordinate pairs.
Each nonzero binary normal defines one hyperplane. The screen finds
162 hyperplanes with no nonzero word below weight four, counted across
the representative graphs and normals. This count allows equivalent
hyperplanes to occur more than once.

Among the 162, 161 have the three-dimensional witness. The exception
has edge mask 44336, with edges encoded in lexicographic order, and
normal 127. Its 21 weight-four words have maximum clique size four. Let
(W(s)) be the sum of their characters. The exact histogram over the 64
syndromes gives (W(0)=21), value 5 at 21 syndromes, and value (-3) at
42. Thus ((3+W(s))/24) majorizes the indicator of the zero syndrome.
The weight-four moment equations force its expectation to equal (1/8).
The exact primal distribution places mass (1/8) at zero and (1/48)
at each syndrome with value (-3). These masses sum to one and satisfy
all 21 moment equations. The exceptional optimum is therefore exactly
(1/8). The uniform upper bound across all hyperplanes contradicts the
required (1/6).

## Individual pure stabilizer overlaps

For the complete seven-generator syndrome, the same moment LP includes
every nonidentity check of weight at most four. It exactly describes
the possible syndrome distributions of four-uniform mixed seven-qubit
states. To realize a feasible distribution, mix the stabilizer basis
projectors with its masses. Every Pauli outside the maximal subgroup
anticommutes with some generator, so it has zero expectation in each
basis projector.

The verified pure-point optima range from (1/36) to (1/8). Eighteen
of the 59 graph representatives exceed (1/12), and eight attain
(1/8). Summing individual bounds therefore does not exclude every
two-dimensional span of orthogonal stabilizer states from different
stabilizer bases.

Run the graph enumeration and the exact rank-two syndrome check from
this directory.

```sh
c++ -O3 -std=c++17 seed_syndrome.cpp -o /tmp/seed_syndrome
/tmp/seed_syndrome | python3 seed_syndrome.py
```

With SciPy installed, add `--pure` to the Python invocation to check the
pure-stabilizer LPs. HiGHS proposes primal and dual solutions. The
verifier checks feasibility and equality of the objectives with exact
rational arithmetic. [Graph enumeration](seed_syndrome.cpp) · [Syndrome verifier](seed_syndrome.py).
