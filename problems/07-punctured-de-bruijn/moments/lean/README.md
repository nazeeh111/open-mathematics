# Lean check for linear feedback from two-face parity

CubeFaces.lean proves that a Boolean function on the $n$-dimensional
binary cube has a homogeneous linear mask when it vanishes at zero and
has even parity on every coordinate two-face. It also proves that mask
evaluation preserves addition over $\mathbb F_2$.

The cube has exactly $n$ coordinates by construction. A two-face either
lies in one of the two head-coordinate slices or varies the head along
an edge of the tail cube. The proof uses the latter faces to propagate
the head-coordinate difference along every tail edge, so one coefficient
works in both slices. Induction on the zero-head slice supplies the tail
mask and includes the dimension-zero case.

For the moments argument at $n\ge 2$, write $P$ for the coordinates
fixed to one and $Z$ for those fixed to zero, so $|P|+|Z|=n-2$. Index
the feedback bit by the next shift outside the window. Over $\mathbb F_2$,
the parity of this face is
$$
\sum_{x\in \{0,1\}^n} f(x)\prod_{j\in P}x_j\prod_{j\in Z}(1+x_j)
=
\sum_{J\subseteq Z}\ \sum_{x\in \{0,1\}^n}
f(x)\prod_{j\in P\cup J}x_j .
$$
The term at the zero vertex vanishes because $f(0)=0$. The remaining
vertices correspond bijectively to the cyclic windows. Each inner sum
counts, modulo two, the positions with ones at the feedback shift and
at the shifts in $P\cup J$. These are distinct and use at most $n-1$
shifts in total. Thus even parity of all such lower moments implies
the two-face premise. For dimensions zero and one there are no
two-faces. This inclusion-exclusion step is a paper argument. The Lean
result takes two-face parity as its premise, and the propagation of
lower moment parity from the original cycle hypotheses remains open.

Run from this directory with Lean 4.19.0.

    build_dir=$(mktemp -d)
    lean -o "$build_dir/CubeFaces.olean" CubeFaces.lean
    LEAN_PATH="$build_dir" lean Acceptance.lean

The acceptance file checks the general mask and additivity statements.
It also checks a concrete three-dimensional mask and the odd two-face
of the Boolean AND function.
