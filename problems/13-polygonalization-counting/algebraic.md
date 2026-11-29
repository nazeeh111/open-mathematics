# Local Pfaffian obstruction

Put four terminals in cyclic order around a disk. A segment goes straight through from terminal 1 to 3 or from 2 to 4. A binary occupancy signature assigns weight 1 to an empty disk or either single segment, and weight 0 to bends and simultaneous occupancy of the two crossing segments. In the terminal order, this tensor is
```text
F = |0000> + |1010> + |0101>.
```

There is no planar matchgate realizing this signature, even with complex weights and an independent invertible binary basis change at each terminal. This obstructs a pointwise Pfaffian encoding of the crossing-exclusion constraint with one binary variable per terminal.

## Matchgate identity

A planar matchgate signature gives weighted perfect-matching sums as the external vertices are deleted according to the terminal bits. Such a signature has fixed parity and satisfies the matchgate identities. In the even case the four-terminal identity is
```text
G0000 G1111 - G1100 G0011 + G1010 G0101 - G1001 G0110 = 0.
```
Each term uses a complementary pair of bitstrings, and the identity for odd parity has the same complementary-pair form on the four odd pairs. Both follow from (2.6) with complementary indexing strings of the opposite parity. [Cai and Gorenstein, Matchgates Revisited, §2.4](https://theoryofcomputing.org/articles/v010a007/v010a007.pdf).

Only the pair `1010,0101` has two nonzero entries in the signature above, giving an immediate violation. More generally, if the empty state has weight $c$ and the two straight single-segment states have weights $a,b$, all nonzero, while bends remain forbidden, the identity forces weight $-ab/c$ on the simultaneous pair. With unit weights this is the signed crossing value $-1$. It still contributes whenever both segments occur. A product of such signs gives weight $+1$ to configurations with an even positive number of crossings.

## Independent binary basis changes

Suppose $G=(M_1\otimes M_2\otimes M_3\otimes M_4)F$ is a matchgate signature with each $M_i$ invertible. For each terminal write $x_i=M_i|0\rangle$ and $y_i=M_i|1\rangle$. Group the opposite terminal pairs $13$ and $24$. In the respective ordered bases
```text
(x₁ ⊗ x₃, y₁ ⊗ y₃)   and   (x₂ ⊗ x₄, y₂ ⊗ y₄),
```
the coefficient matrix of $G$ is
```text
[[1, 1],
 [1, 0]].
```
It has rank two. Therefore, the span of the displayed two vectors on each side is exactly the support of the corresponding tensor flattening. Each span contains only two product lines. In local bases $(x_i,y_i)$, a linear combination of its generators is a diagonal $2\times2$ matrix, whose rank is one precisely when exactly one coefficient is nonzero.

Put $Z=\operatorname{diag}(1,-1)$. Fixed parity makes $G$ an eigenvector of $Z^{\otimes4}$. Hence $Z\otimes Z$ on each side preserves its flattening support. It takes product lines to product lines, so on each side it either rescales or swaps the two displayed lines. Such actions on the coefficient matrix permute rows and columns and rescale them by nonzero numbers. The unique zero must stay in its corner. Therefore neither side swaps its lines.

In particular, $x_1\otimes x_3$ is a $Z\otimes Z$ eigenvector, which forces $x_1$ and $x_3$ to be $Z$ eigenvectors. Apply the same argument to each remaining generator. Each $M_i$ then sends its two basis vectors to distinct coordinate axes with nonzero scale factors. The only possible basis changes are independent bit flips and diagonal rescalings. These preserve the number of complementary pairs with two nonzero entries. Thus $G$ still has exactly one such pair, violating the four-term identity at its parity.

This argument concerns the four-terminal tensor and every exact realization of it by a single planar matchgate through independent binary basis changes. It leaves open constructions with larger terminal state spaces, nonlocal encodings, and algorithms using other representations.

## Total turning also misses crossings

Take the general-position points below, labeled 0 through 4.
```text
(4, 2), (9, 3), (2, 9), (5, 1), (1, 0)
```
The closed order `0,1,2,4,3` is simple. The closed order `0,1,4,3,2` has two proper crossings, between edge `3–2` and edges `0–1` and `1–4`. Both orders have turning number $+1$. Thus an exact total-turning filter that retains simple polygons can also retain a self-crossing cycle even on five points in general position.

Run `python3 verify_algebraic.py` in this directory. It checks both cycles with integer orientation and direction tests. It also checks the complementary-pair obstruction for every bit-flipped support. The arbitrary-basis result follows from the flattening argument above.
