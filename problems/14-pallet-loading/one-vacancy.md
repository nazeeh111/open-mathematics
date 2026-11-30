# One vacant cell admits an exact packing criterion

Let $a,b\ge 2$ be coprime integers, and let the pallet have positive integer dimensions $A,B$. For a specified unit cell, a nonnegative fractional exact cover of the other cells by integral placements exists if and only if an ordinary tiling of those cells exists. A feasible mask can be tiled with at most eight homogeneous grids. When $AB=nab+1$ for positive $n$, the hole need not be specified, and deciding whether $n$ tiles fit takes polynomial bit time.

This is a test of the proposed lifting strategy from fractional exact covers of integral masks to ordinary packings. Here the mask has precisely one vacant cell, and the exact cover gives that cell load zero and every other cell load one. We make no priority claim.

## A fractional cover determines the hole residues

Take the hole at lower-left coordinate $(x,y)$ and denote the distances from its sides to the pallet edges by

$$L=x,\qquad R=A-1-x,\qquad D=y,\qquad U=B-1-y.$$

Except on the empty $1\times 1$ mask, all four distances must be positive. For instance, suppose the hole is on the bottom edge of a pallet having both dimensions at least two. All positive-weight tiles meeting either existing flank cell of the hole start at that edge and extend at least two rows inward. Since each flank has load one, the cell directly above each flank already has load one from those tiles. To cover the cell directly above the hole, a width-at-least-two tile must cover at least one of these already full cells. Such a tile cannot itself be part of the flank load, since then it would also cover the hole. The same argument uses the single available flank at a corner. A one-dimensional pallet admits no tile, so only the empty mask can be covered in that case.

Fix $m\in\{a,b\}$. Let $u_i$ and $v_j$ count columns and rows in each class modulo $m$. The pallet's residue table is $u_i v_j$. Each tile has one side equal to $m$, so its residue table is constant along one axis and has zero mixed differences. This remains true for any real weighted sum of legal placements. The hole contributes one at the pair $(i_0,j_0)=(x\bmod m,y\bmod m)$, so for every $i\ne i_0$, $j\ne j_0$ the mixed difference gives

$$(u_{i_0}-u_i)(v_{j_0}-v_j)=1.$$

Each factor can only be $-1$, $0$ or $1$. Hence $i_0$ and $j_0$ are either both unique high classes or both unique low classes. The high classes are the initial residues smaller than the dimension's remainder modulo $m$. A unique high class means $A\equiv B\equiv 1\pmod m$ and $i_0=j_0=0$. A unique low class means $A\equiv B\equiv -1\pmod m$ and $i_0=j_0=m-1$. These alternatives reduce to the following conditions on the four distances.

| Choice for modulus $m$ | Pallet dimensions modulo $m$ | Each of $L,R,D,U$ modulo $m$ |
| --- | --- | --- |
| High | $1$ | $0$ |
| Low | $-1$ | $-1$ |

For $m=2$, the dimension residues coincide, so the hole may select either distance residue.

## Four rectangles tile every compatible mask

For any interior hole satisfying the table for each modulus, partition the rest of the pallet as follows.

| Lower-left corner | Dimensions |
| --- | --- |
| $(0,0)$ | $(L+1)\times D$ |
| $(x+1,0)$ | $R\times(D+1)$ |
| $(x,y+1)$ | $(R+1)\times U$ |
| $(0,y)$ | $L\times(U+1)$ |

If the moduli select different rows of the table, all distances are divisible by the modulus selecting high, and all incremented distances are divisible by the other modulus. Each of the four rectangles is therefore a homogeneous grid.

If both select high, the distances are positive multiples of $ab$. If both select low, the incremented distances are positive multiples of $ab$. In either case, each rectangle has a side divisible by $ab$ and the other side has length $N\ge ab-1$. Take $0\le j<a$ with $bj\equiv N\pmod a$. Then $bj\le b(a-1)\le ab-1\le N$, so $N=ia+jb$ for some $i\ge 0$. Split that side into lengths $ia$ and $jb$ and tile each nonempty band as a homogeneous grid. This uses at most two grids per rectangle and proves sufficiency for the specified hole.

## Testing an unspecified hole

For each of the at most four assignments of high or low to the moduli compatible with $A,B$, compute the common distance residue $r\pmod{ab}$ by the Chinese remainder theorem. Both $x$ and $y$ must have residue $r$. Conversely any $x\equiv y\equiv r\pmod{ab}$ in the interior gives all four required distances because the pallet dimensions passed the table test. Choose the least positive representative for both axes, using $ab$ for residue zero, and accept exactly when it is at most $\min(A,B)-2$. The arithmetic and the resulting grid certificate have polynomial bit complexity.

If a real packing attains a positive count $n$ with $AB=nab+1$, floor the tile coordinates as in the [discretization proof](README.md#discretization-and-the-explicit-witness). The resulting packing covers every unit cell except one, so the free-hole criterion also decides the real-placement question on this promise. The proof for a specified hole starts with integral placements and exact cell loads. It leaves general placement-LP feasibility and other waste sizes open.

Run `python3 -m unittest -v test_one_vacancy` from this directory to compare the criterion with exhaustive placements on small pallets, expand representative grids for each sign case, and check a construction with thousand-bit tile sides.
