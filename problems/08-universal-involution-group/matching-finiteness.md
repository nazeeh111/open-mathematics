# Two disjoint commuting pairs give a finite group of order at most $2^{18}$

The largest admissible group on four marked involutions $a,b,c,d$ subject to $[a,b]=[c,d]=1$ has order **$2^{18}$** and nilpotency class **five**. Here admissibility means $(xy)^4=1$ for every square-one pair $x,y$. Every admissible subgroup with those four marks is a quotient of this finite group.

## An ordinary upper bound

Let $A=\langle a,b\rangle$ and $B=\langle c,d\rangle$. All elements of $A$ or $B$ have square one. Each cross commutator $[u,v]$ for $u\in A,v\in B$ is square-one by admissibility. There is also a useful consequence for commuting square-one $u,v$ and square-one $x$. Put $p=[x,u]$ and $q=[x,v]$. Then
$$
[x,uv]=q p^v
$$
has square one since $uv$ does. Thus $q$ commutes with $p^v$. Since $q$ also commutes with $v$, conjugating by $v$ proves $[p,q]=1$.

The [presentation](matching_quotient.g) uses the defining mark relations, the resulting commutator relations, and the fourth-power laws on a finite set of square-one words. That set consists of the six nonidentity words in the two free Klein groups, their cross commutators, and the conjugates of those six words by one of the six. Every computed relator in the default presentation holds in any admissible group with the specified marks. Reducing its words in the free product of the two Klein groups uses the six defining mark relations.

The ordinary coset enumeration for the triple $a,b,c$ uses the retained relators involving only those letters. Its completed table over the trivial subgroup has 64 rows. The corresponding subgroup of the full presentation therefore has order at most 64. The full ordinary coset table over this subgroup completes with 4,096 rows. Hence the presented group has order at most $64\cdot4096=2^{18}$. The relative table uses a 100,000-coset cap, and the triple table uses a 4,096-coset cap.

Independently, GAP's 2-quotient algorithm gives order $2^{18}$ and class five in its exponent-two central series, with successive ranks $4,4,4,2,4$. The ordinary presentation therefore maps isomorphically onto its computed 2-quotient. The ordinary finiteness proof is the completed coset enumeration.

## Admissibility of the finite model

The [admissibility check](matching_admissibility.g) confirms that this group $P$ has ordinary class five and verifies the pair law for all its involutions. Let $L=\gamma_4(P)$. It checks that $L$ is abelian of exponent at most four and $\gamma_5(P)$ is elementary abelian. Also $[L,P]\le\gamma_5(P)$ is central. For any $x\in P$ and $z\in L$, class-two collection in $\langle x,z\rangle$ gives
$$
(xz)^4=x^4 z^4[z,x]^6=x^4.
$$
Thus the fourth power of a product depends only on the cosets modulo $L$ of its two factors. The verifier enumerates the cosets in $P/L$ and keeps one square-one lift whenever one exists. There are 244 such cosets. All 29,646 unordered pairs of distinct cosets pass, and a pair from the same coset has product in $L$ and fourth power one. Hence the finite upper model is admissible, proving the asserted exact order and class.

Run with GAP 4.15.1 from this directory. The workspace cap used for verification was 512 MiB.

    gap -q -b -T -K 512m -c 'Read("matching_admissibility.g"); ForceQuitGap(0);'
