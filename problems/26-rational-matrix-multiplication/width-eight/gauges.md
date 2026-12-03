# Lower bounds for transformed first-input dictionaries

For either the DPS seed or the archived Cloudroom shear in its stored orientation, compose every first-input form with the same invertible rational map $H:M_4\to M_4$. Any rational multiplication scheme whose first-input forms all belong to this transformed dictionary needs **at least 48 products** if $L=H^{-1}$ is a sum of at most two maps of the form $X\mapsto P X Q$. Arbitrary repetitions, omissions and rational rescalings are allowed. The other two factors are completely free.

This rules out every channel change for the [width-eight duplication construction](README.md), including arbitrary non-diagonal $P,Q$ whenever $D$ is invertible. More generally, any rectangular embedding of width **at most eleven** in which the square-mode dictionary comes from duplicating one of these two seeds has the same obstruction. Width limits the number of summands in $D$, and $L=D^\dagger$ has the same number. This conclusion applies in the orientation with the certified dictionary on the square mode.

## Two exact rank tests

Change the first variable to work with the original forms $U$ and the target $L(A)B$. Write $L_{mk,ij}=L(E_{ij})_{mk}$. The coefficient of $A_{ij} B_{kl}$ in output $mn$ is $L_{mk,ij}\delta_{ln}$. Grouping rows as $(l,i,k)$ and columns as $(n,m,j)$ gives four diagonal copies of the partial transpose $K_{ik,mj}=L_{mk,ij}$. A single product contributes rank $\operatorname{rank}U$. Exchanging $i,j$ on opposite sides of the flattening instead gives four copies of a matrix of rank $s$, the rank of the realignment with indices $(m,i),(k,j)$. This is exactly the minimum number of two-sided summands $P X Q$ expressing $L$. Hence the sum of the first-factor ranks is at least $4\max(s,\operatorname{rank}K)$.

Use the eight probes $T$ from the [dictionary proof](../factor-dictionary.md). The [checker](gauge_probes.py) independently regenerates their incidences for both seeds. For every dictionary entry $U$, the number of those probes on which it is nonzero plus its matrix rank equals two. Contracting the new target at $T$ gives left multiplication by $L(T)$, a linear map of rank $4\operatorname{rank}L(T)$. Summing and combining the inequalities gives
$$
 r\ \ge\ 2\left(\max(s,\operatorname{rank}K)+
                  \sum_T\operatorname{rank}L(T)\right).
$$
The eight four-element supports are disjoint, so independently $r\ge4\sum_T\operatorname{rank}L(T)$. In particular, a putative 47-term scheme using such a dictionary must have probe-rank sum at most eleven, and that sum plus the larger flattening rank at most 23.

For $s\le2$, write the ordinary matrix of $L$ as $A\otimes B+C\otimes D$ (absorbing right-factor transposes into $B,D$). Partial transpose on the first factor preserves its determinant. For invertible $A$, factor $A\otimes I$ on the left and $A^t\otimes I$ on the right of the respective matrices. The remaining determinants are those of $I\otimes B+X\otimes D$ and $I\otimes B+X^t\otimes D$ with $X=A^{-1}C$. They agree because every square matrix is similar to its transpose. Replace $A$ by $A+tI$ and use polynomial identity to remove the invertibility requirement on $A$. Since $L$ is invertible, $K$ has rank sixteen and all eight images $L(T)$ have rank at least one. The displayed bound gives 48. An independent Codex reviewer checked the determinant argument and the coefficient grouping.

## A channel change that deletes one slot

Individual slots can vanish under general channel changes. Set $P=\operatorname{diag}(0,1,0,1)$ and $Q=E_{11}$. Let $T$ have successive rows $(0,1,0,0),(1,0,0,0),(0,-1,1,0),(0,-1,0,1)$. Set $S=K\operatorname{diag}(T,T)$, where $K$ cycles standard basis vectors $e_1\to e_5\to e_6\to e_1$. The right factor of DPS slot 10 is proportional to $uv^t$ with $u=(1,0,-1,0)^t$ and $v=(0,1,1,1)^t$. Since $P^t u=0$ and $Tv=e_1$, both copies of this slot disappear. An independent exact reconstruction found one zero group, nine rank-one groups and 38 rank-two groups. The resulting 85 products passed all 4,096 coefficient tests.

More generally, for a coordinate projection $P$ and a prescribed set of right factors $V_r$, let $A_0$ span the transposed rows of $(I-P)V_r$ and $A_1$ those of $PV_r$. Simultaneously killing both right copies for all the selected slots requires $S(A_0\oplus A_0)\subset\ker[I,0]$ and $S(A_1\oplus A_1)\subset\ker[I,I]$. These are equivalent to the row conditions of the restricted right factors. The two target kernels are complementary four-spaces. Such an invertible rational $S$ therefore exists exactly when both $A_i$ have dimension at most two and $A_0\cap A_1=0$, by extending bases. The dictionary bound controls the total cost even when these deletion conditions hold.

## Testing a change of four binary indices

Split the row and column of a four-by-four input into two binary indices each, after arbitrary independent permutations of the four row labels and four column labels. Exchange the inner row bit and the outer column bit. For $T=pq^t$, the resulting $L(T)$ is the Kronecker product of the two-by-two reshapes of the relabeled $p,q$. Its rank is the product of their ranks. This map has $s=4$ (the exchanged two-dimensional wires give four independent matrix-unit summands). It can occur in a width-sixteen rectangular embedding.

Enumerate all 40 signed projective vectors with entries in $\{0,1,-1\}$ (first nonzero entry positive). For each of their 1,600 outer products $T$, obtain an inequality from its support:
$$
 \sum_{i:U_i(T)\ne0} n_i\ \ge\ 4\operatorname{rank}L(T),
$$
where $n_i$ counts the terms using dictionary entry $i$. Each pair of row and column relabelings gives one of nine demand profiles, because there are three distinct determinant-zero tests on four relabeled vector entries. A nonnegative rational combination of these inequalities with every total coefficient at most one is a certified lower bound on $\sum n_i$. The [exact weights](gauge-probes.json) rule out 47 for every tested relabeling on both seeds. On the original ordering the lower bound is 48. These certificates cover coordinate relabelings and this specific exchange of binary indices. General width-sixteen embeddings and unrestricted rational dictionaries remain open.

Run the standalone check with Python 3. Optional flag `--discover` regenerates the weights using SciPy before checking them with rational arithmetic. The general determinant proof is mathematical. The earlier Lean theorem covers the width-to-realignment constraint.

```sh
python3 gauge_probes.py
```
