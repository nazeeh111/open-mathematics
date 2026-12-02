# At least four ternary stabilizer bases would be needed

Let $P$ be a rank-eight projector on eight qutrits for which $P/8$ has all four-site marginals equal to $I_{81}/81$. **Its range cannot have an orthonormal basis of stabilizer states drawn from three or fewer unsigned stabilizer groups.** This is a necessary condition on the ternary range of a rank-five AME isometry. In fact the proof uses only an equally weighted mixture of eight stabilizer states with flat four-site marginals; orthogonality of the eight states is not needed for the exclusion.

An unsigned stabilizer is an eight-dimensional Lagrangian subspace of the sixteen-dimensional ternary Weyl label space. Its simultaneous eigenbasis contains all phase-character choices. Call a one-dimensional Weyl subspace *low* when its support has size at most four. For an individual column the dimension of the subgroup supported in a four-set is at most one, since a stabilizer marginal has largest eigenvalue $3^s/81$ for subgroup dimension $s$ and its contribution cannot exceed $8I/81$. Call a cut deficient when this dimension is one. A pure column has the same deficiency on complementary sides. Any low line present in the unsigned groups must occur in exactly three or six columns, counting multiplicities: the nonzero expectation values are cube roots of unity, and their sum must vanish. Every used group has a low line because no pure AME(8,3) exists. [Derivation](five_glue.md).

For one or two groups these conditions are already inconsistent. For three, the positive group multiplicities must be $(1,2,5)$ or $(2,2,4)$; checking the partitions of eight requires every group to participate in a subset of multiplicity three or six. In the first case each low line occurs in groups of sizes one and two or one and five. In the second case each occurs in the group of size four and exactly one of the two groups of size two. Call the common group the center and the other two the leaves. The center's low lines partition into the two leaf low-line sets. Their deficient cut pairs also partition the center's deficient cut pairs: if both leaves were deficient on the same side, the center would contain two distinct lines there, violating the one-dimensional bound.

## Using the length-eight classification

For each admissible unsigned group let $D$ be its number of deficient unordered four-versus-four cuts and $r$ the dimension spanned by its low lines. Danielsen's classification gives 817 length-eight representatives, including decomposable ones. The [verifier](five_catalogue.py) reads all 817 and drops those with a supported subgroup of dimension at least two on some four-set. In graph coordinates a label is $(x,Gx)$; for each four-set $S$, the supported $x$ vectors are the kernel of $G_{S^c,S}$, extended by zeros. This gives $D$, all low lines, and their span rank by arithmetic over $\mathbb F_3$. These quantities are invariant under local symplectic changes and party permutations. [Classification and database](https://www.codetables.de/larsed/nonbinary/) · [Danielsen, classification of Hermitian self-dual additive codes over GF(9)](https://arxiv.org/abs/1106.2428).

The observed sets are
$$
D\in\{8,9,11,12,14,15,17,18,20,21,23,35\},\qquad
D\bigm|_{r<8}\in\{9,11,17,21,23,35\}.
$$
Each leaf has $r<8$ since its low lines also belong to the distinct center. The only sums of two admissible leaf counts that belong to the center list are $9+9=18$ and $9+11=20$. Every eligible leaf with $D=9$ or $11$ has $r=7$. Its low lines therefore span a hyperplane in the center. That hyperplane contains no low line from the other leaf: it lies in the first leaf's unsigned group, and no line can occur in all eight columns.

### Why the two hyperplanes cannot exist

Let $f,g$ be nonzero functionals defining these two hyperplanes in the center. On every central low line exactly one vanishes. Consequently the hyperplane $K=\ker(f+g)$ in the center contains **no** low line.

For any such seven-dimensional ternary stabilizer subgroup $K$, its four Lagrangian extensions correspond to the four lines in the two-dimensional symplectic quotient $K^\perp/K$. On any four-set $S$, exactly one extension is deficient. Indeed, the restriction of $K$ to $S$ has rank seven (a nonzero kernel would be a low line on $S^c$). The Weyls supported on $S$ that commute with $K$ therefore have dimension $8-7=1$. This line is outside $K$ and belongs to exactly one extension. Hence the four extensions partition the 35 deficient cut pairs between them.

Each extension must be deficient on at least eight cut pairs. For a pure eight-qutrit state let $A_j$ denote the total squared expectations of a local Hilbert–Schmidt operator basis of exact weight $j$, normalized so that each nonidentity Weyl of a stabilizer contributes one. The [swap inequality](sector-purity.md) gives $A_4\ge 32+19A_1+3A_2+A_3$. For these extensions each deficient oriented four-set supports exactly two nonidentity Weyls. Counting low Paulis on oriented sets yields $4D=35A_1+15A_2+5A_3+A_4\ge32$. Thus no extension can be deficient on more than $35-3\cdot8=11$ cut pairs. This contradicts the center count of 18 or 20.

A separate finite cross-check enumerates all projective hyperplanes in each of the six candidate centers. The counts of rank-seven traces on the low lines are respectively 813, 1153, 1153, 813, 910 and 1180. No complementary pair occurs.

The same extension argument rules out any selection of columns from the four bases extending one fixed seven-dimensional unsigned group, regardless of phase-character choices. If that common group has a low line, it occurs in all eight columns. Otherwise each used extension has an exclusive deficient cut, forcing its multiplicity to be divisible by three. Neither case is compatible with eight columns.

## Replay

The records are sorted by length. The verifier needs only the first 524,288 bytes of the public compressed archive; it also accepts the entire archive. It checks the SHA-256 of the extracted length-eight records before using them.

```sh
curl -fLsS --range 0-524287 https://www.codetables.de/larsed/nonbinary/selfdualcodes3.txt.bz2 -o /tmp/ame86-ternary-codes.bz2
python3 five_catalogue.py /tmp/ame86-ternary-codes.bz2
```

As an additional arithmetic check, for a symmetric graph adjacency matrix $G$ on eight sites the sum of its 35 cross-determinant squares is $-\operatorname{haf}(G)^2$ modulo three, where the hafnian sums the edge-weight products over perfect matchings. In the determinant expansion, an ordered pair of perfect matchings with $c$ alternating components (counting doubled edges) contributes on $2^{c-1}$ unordered cuts. Its sign product on each is $(-1)^{4-c}$, the sign of a permutation of four letters with $c$ cycles. The combined coefficient is always $-1$ modulo three. Thus $D\equiv35+\operatorname{haf}(G)^2\pmod3$, an identity checked on every retained graph.
