# A restriction-norm obstruction

Let finite groups \(G,H\) have identical ordinary character tables, with matching irreducible rows \(\chi,\psi\). Suppose \(G'\) is abelian, and write \(n=|G:G'|=|H:H'|\). For each such pair of rows, compute the integer

\[
q(\chi)=\frac{\chi(1)^2}{\langle \chi|_{G'},\chi|_{G'}\rangle_{G'}}.
\]

The table identifies its identity column as the unique column with strictly positive real entries throughout. Indeed, the regular character vanishes off the identity, and it is the sum of the irreducibles with their positive degrees as coefficients. The degree-one rows then identify the derived-subgroup columns by their common kernel. Column orthogonality gives each centralizer order, so the table also gives every class size and the inner product in the denominator. In particular, \(q(\chi)\) agrees with the same expression for \(\psi\) on \(H'\).

By Clifford's theorem, the restriction of \(\chi\) consists of \(t_G\) distinct linear characters of \(G'\), each with the same multiplicity \(e_G\). Its norm is \(t_Ge_G^2\) and its degree is \(t_Ge_G\). Hence \(q(\chi)=t_G\), the size of a conjugation orbit, which divides both \(n\) and \(\chi(1)\).

On \(H'\) write the corresponding restriction of \(\psi\) as \(e_H\) times the sum of \(t_H\) distinct irreducibles of common degree \(d\). The norm is \(t_He_H^2\) and the degree is \(t_He_Hd\), so

\[
t_G = t_H d^2.
\]

Every irreducible of \(H'\) lies below an irreducible of \(H\), by induction and Frobenius reciprocity. Thus each irreducible degree \(d\) of \(H'\) has \(d^2\mid n\), and each row of \(H\) above it has a degree divisible by \(d^2\). In particular, \(H'\) is abelian whenever the abelianization index is squarefree, whenever all table degrees are squarefree, or whenever \(n\) and \(|H'|\) are coprime. For the last claim use the standard divisibility of irreducible degrees by the group order. The per-row condition can also rule out cases beyond these three sufficient conditions because it uses \(q(\chi)\) directly.
