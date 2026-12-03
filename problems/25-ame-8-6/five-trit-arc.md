# A rank-nine ternary sector with five minimum-rank five-site reductions

An explicit four-uniform mixed state of eight trits has rank nine and attains the five-trit rank floor 27 on five subsets. It uses a Hermitian-self-orthogonal linear code of dimension three over the nine-element field. Five is the maximum within this sector when the eight projective columns are distinct. Allowing repeated columns raises that maximum to eight, but every such repeated-column state violates the [six-trit rank floor](six_sector.md) required of an AME(8,6).

## Exact construction

Use $\mathbb F_9=\mathbb F_3[i]/(i^2+1)$, and write $a+bi$ as the digit $a+3b$ for $0\le a,b<3$. The generator matrix has the following eight columns in order, each written top to bottom.

```text
100 010 001 542 201 037 320 321
```

Its three rows are independent, and $G\overline G^{\mathsf T}=0$, with $\bar x=x^3$. Interpret each codeword $uG=x+iz$ as a ternary Pauli label $(x,z)$. The imaginary part of the Hermitian form yields the symplectic form up to sign, so all these labels commute. The resulting 729 displacements, with the phase convention of the [earlier rank-nine construction](five-trit-seed.md), average to a projector of trace nine. The normalized state is this projector divided by nine. Direct enumeration gives the following weight distribution.

| Weight | 0 | 1–4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|
| Words | 1 | 0 | 40 | 104 | 312 | 272 |

Every four-site state is therefore $I_{81}/81$. On U the rank is $3^{|U|}/9^{3-r}$, where r is the column rank over $\mathbb F_9$ on the complement. Indeed $uG$ is supported in U exactly when u annihilates those columns. The five-site states have rank 27 on the masks **59, 79, 188, 217, 234**, and rank 243 on the remaining 51 masks. Masks start at site zero with weight one.

## Finite classification

Consider any dimension-three $\mathbb F_9$-linear ternary stabilizer of length eight giving a four-uniform rank-nine state. Since the code is linear over $\mathbb F_9$, vanishing of the symplectic form on all row combinations forces both components of the Hermitian form to vanish. Four-uniformity means that no four columns, counted with multiplicity, lie in a two-dimensional linear subspace. Interpret each nonzero column as a point of the projective plane $\mathrm{PG}(2,9)$, whose lines represent those subspaces. A zero belongs to every line. A triple of columns has rank two precisely when collinear: rank one would put the triple and any additional column on a line, contrary to four-uniformity. Thus the number of rank-27 five-site reductions is the number of collinear index triples.

There is at most one zero. With a zero, all seven other columns are distinct projective points with no collinear triple. Without a zero there is at most one doubled projective point, because the line joining two doubles would contain four columns. Three copies of one point would also put four columns on a line. Consequently every allowable configuration has at least seven distinct nonzero projective points. Among them take three noncollinear points. Their three joining lines together contain at most six of the selected distinct points, since each line contains at most one additional point. A point outside this union completes a quadrangle. Row changes and column rescaling bring this quadrangle to $e_1,e_2,e_3,(1,1,1)$: invert the basis of the first three, then normalize the three nonzero coordinates of the fourth by a diagonal row transformation.

For each possible multiset of four additional normalized projective points or zeros, the [finite verifier](five_trit_arc.cpp) rejects all configurations with four columns on a line. For normalized columns $v_j$ the existence of a self-orthogonal scaling is equivalent to
$$
 \sum_{j=1}^{8}\epsilon_j v_j\bar v_j^{\mathsf T}=0,\qquad
 \epsilon_j\in\{1,2\}\subset\mathbb F_3.
$$
Both nonzero norms occur, since 1 has norm 1 and $1+i$ has norm 2. The verifier represents Hermitian matrices by nine ternary coordinates, checks all 16 possible sums on the extra columns against the 16 possible negatives of the frame sums, and counts each multiset once. These are counts for a fixed normalized frame, without quotienting by its symmetries. Each cell gives the number passing the norm test divided by the number passing the line test.

| Collinear triples | Eight distinct | One doubled point | One zero |
|---:|---:|---:|---:|
| 0 | 210 / 315 | | |
| 1 | 0 / 10,920 | | |
| 2 | 720 / 113,640 | | |
| 3 | 1,320 / 428,340 | | |
| 4 | 6,300 / 601,500 | | |
| 5 | 1,080 / 310,770 | | |
| 6 | 0 / 52,800 | 0 / 7,140 | |
| 7 | 0 / 2,730 | 0 / 47,616 | |
| 8 | 0 / 15 | 270 / 64,422 | |
| 9 | | 0 / 16,008 | |
| 10 | | 0 / 684 | |
| 21 | | | 0 / 1,020 |

An explicit eight-triple example has columns `100 010 001 444 001 480 456 472`. Its two equal columns have rank one; the other six sites therefore have rank $3^6/9^2=9$, below the AME requirement of 13. The same obstruction applies to every doubled projective point. The distinct-column seed supplies a ternary state only. An eight-party AME would require an additional binary coupling satisfying all four-quhex identities.

To reproduce the finite checks from this folder, run

```sh
c++ -std=c++17 -O2 five_trit_arc.cpp -o /tmp/five_trit_arc
/tmp/five_trit_arc
```
