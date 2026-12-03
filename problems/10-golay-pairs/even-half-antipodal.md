# Palindromic antipodal products at lengths divisible by four

Let $n=2m$ with $m$ even. For a row $A$ put $u_i=A_iA_{i+m}$ for $0\le i<m$. In a binary aperiodic Golay pair the following are equivalent.

1. The word $u$ is palindromic for one row.
2. Both agreement masks repeat after $m$ positions.
3. The word $u$ is palindromic for both rows.

In this case the two rows have identical antipodal product words, with exactly $m/2$ negative entries. In particular $8\mid n$.

Use ordinary binary polynomials. Set $K=1+z^m$, $J_n=K^2/(1+z)$, and let $S,T$ be the ordinary and reversed agreement masks. The [selector identity](paper.pdf) for even $m$ is $ST=J_n(S\cap T)$. As in the [odd-half calculation](antipodal-asymmetry.md), the fold of $S+T$ modulo $K$ is $F+F^*$ for either row, where $F_i=[u_i=-1]$. The coefficient proof of this last identity uses the forced complementing mirror and is independent of the parity of $m$.

Suppose $u$ is palindromic for either row. Then $S\equiv T\pmod K$. For each irreducible $p$ dividing $K$, let $a$ be its multiplicity in $K$. If $p^a$ fails to divide $S$, the congruence gives $S$ and $T$ the same multiplicity $v<a$. Their product would have multiplicity $2v\le 2a-2$, whereas the factor $J_n$ requires at least $2a-1$ even when $p=1+z$. Thus $K$ divides both $S$ and $T$. Divisibility by $K$ in width $2m$ is exactly repetition of the two halves. Conversely two repeating masks have fold sum zero, proving palindromicity for each row.

The ordinary agreement mask repeating means $A_i B_i=A_{i+m}B_{i+m}$ for each $i$. Multiplying by $B_iA_{i+m}$ gives equal antipodal products for the two rows. Cancellation at lag $m$ now reads $2\sum_i u_i=0$. A palindrome of even width has an even number of negative signs, so $m/2$ is even.

The divisibility conclusion is attained. At length eight take $(1,1,1,1,1,-1,-1,1)$ and $(1,1,-1,-1,1,-1,1,-1)$. The respective positive-lag vectors are $(3,0,1,0,-1,0,1)$ and its negative. Both antipodal product words are $(1,-1,-1,1)$. The [direct control](even_half_antipodal.py) also checks the equivalence for every pair at lengths four, eight, twelve and sixteen.

## Recovering both agreement folds from their difference

More generally let $D=S\bmod K$, $E=T\bmod K$, and $C=D+E$. For every irreducible power $p^a\parallel K$ the unordered pair of residues of $D,E$ modulo $p^a$ is exactly $\{0,C\bmod p^a\}$. Indeed both valuations cannot be less than $a$, since their sum would be at most $2a-2$. At least one residue vanishes and their sum fixes the other. When $C$ has order $c<a$ at $p$, the selector with the zero residue must even have order at least $2a-c-[p=1+z]$.

For the isolated requirement $J_n\mid ST$, these residue assignments are sufficient. Choose a zero residue for one factor on each component on which $C$ is nonzero, then lift that zero to zero modulo $p^{2a-[p=1+z]}$. On a component where both residues vanish, divisibility by $p^a$ for each already suffices. The Chinese remainder theorem supplies polynomial lifts for these independent prescriptions. This sufficiency concerns unrestricted polynomial representatives. The ordinary coefficientwise intersection identity, normalized widths, and sign conditions still have to be checked for a binary pair.

The two folded masks are palindromes in width $m$ by the forced complementing mirror. Thus the choice of which selector vanishes must agree at a factor and its reciprocal whenever $C$ is nonzero on that component. If $r$ reciprocal orbits are active, there are at most $2^r$ ordered fold pairs, or $2^{r-1}$ up to exchange when $r>0$. This applies at every length divisible by four. The [length-164 lift](length164/defect-lift.md) uses the stronger ordinary tests after this step.

[AntipodalDistance.lean](lean/AntipodalDistance.lean) independently proves that at length $4q$ the raw reversal distance of each row is $2q$ modulo four, using the ordinary binary-row hypotheses. The polynomial component argument above is a written proof.
