# When can a rectangular embedding change the square input?

[Transformed-dictionary lower bound](gauges.md) covers arbitrary channel changes for both seeds, and an exact probe certificate also excludes one width-sixteen construction.

**Partial result.** For inner width below eight, allowing an arbitrary rational linear map on the square input gives exactly the same attainable product counts as fixing that input, under the regrouping procedure of the [five-channel study](../restriction/regroup.md). Its sharp minima are therefore 52, 52, 52 and 51 even with this freedom. Width eight admits a different class of embeddings. The unrestricted 47-product question remains open in this investigation.

## Proof of normalization

Write the square tensor as $\operatorname{tr}(ABC)$. Suppose linear maps $H,F,G$ into the three rectangular spaces satisfy $\operatorname{tr}(H(A)F(B)G(C))=\operatorname{tr}(ABC)$ for every input. If $H(A)=0$, setting $B=I$ and varying $C$ gives $A=0$. Thus $H$ is invertible. With the trace adjoint defined by $\operatorname{tr}(H(A)Y)=\operatorname{tr}(A H^\dagger(Y))$, put $D=(H^\dagger)^{-1}$. Then $F(B)G(C)=D(BC)$.

Flatten the coefficients of this last identity into a matrix with row $(k,i,a)$ and column $(l,b,j)$, extracting the coefficient of $B_{ak}C_{lb}$ in output entry $ij$. The rectangular product factors this matrix through the $p$ inner coordinates. The other side is block diagonal with four copies of $R_{ia,bj}=D(E_{ab})_{ij}$. Thus $4\operatorname{rank}R\le p$. In fact the bound for a prescribed $D$ is exact. A rank factorization writes $D(X)=\sum_{t=1}^s P_t X Q_t$, where $s=\operatorname{rank}R$. Concatenating the $P_tB$ horizontally and the $C Q_t$ vertically realizes width $4s$.

For $p<8$, $D$ invertible forces $s=1$, so $D(X)=P X Q$ with both $P,Q$ invertible. Then $H(A)=Q^{-1} A P^{-1}$. Make the invertible square change of variables $(A,B,C)\mapsto(QAP,P^{-1}B,CQ^{-1})$. It preserves the square trace product, sets the first map to the identity, and leaves $F'(B)G'(C)=BC$. Invertible changes on individual modes preserve zero factors, proportionality and the matrix rank of every grouped slice. The previous sharp counts consequently apply to the same seeds and regrouping choices. For widths six and seven this proves normalization alone.

[Lean 4 proof](../restriction/lean/) covers the coefficient identity, the width bound from any invertible minor, and the outer-product conclusion at width below eight. The trace-adjoint reduction and transfer of regrouping counts above are mathematical arguments. An independent Codex reviewer checked the normalization and the boundary example.

## Width eight

Take $E=E_{11}$, $D(X)=X+EXE$, $H(A)=A-EAE/2$, $F(B)=[B,EB]$ and $G(C)=[C;CE]$ (vertical stacking). Here $D$ is invertible and its realignment has rank two since $I,E$ are linearly independent. This attains the first width at which normalization can fail.

For the finite search, duplicate a 48-term square scheme to obtain 96 rectangular terms, as in the [Lille catalogue](https://fmm.univ-lille.fr/4x4x8.html). Take $D(X)=X+PXQ$ with nonempty proper diagonal coordinate projections $P,Q$. Insert a signed channel permutation $S$ between $[B,PB]$ and the vertically stacked $C,CQ$, multiplying the former by $S$ and the latter by $S^{-1}$. For each original slot, the two copies share their first factor. Refactor the sum of their two remaining outer products at its exact matrix rank. Total cost is the sum of those 48 ranks. This procedure keeps different original slots separate.

For each seed the census covers $14^2\binom84 4! 2^4=5{,}268{,}480$ cases. A simultaneous permutation of the four square inner coordinates sorts the wires in the first layer. Simultaneous sign changes on those coordinates make the first-layer signs positive. Both operations preserve every grouped rank. The minimum was **60** for each seed, attained in 32 enumerated cases each. The reconstruction uses rational elimination and tests all 4,096 coefficients of an attaining scheme for each seed. [DPS output](dps.txt) · [Cloudroom output](shear.txt)

There is also an infinite family with a simpler obstruction. Allow an arbitrary rational invertible two-by-two channel change independently at each inner index $k$, with no mixing between different indices. On inputs supported only in column $k$ of $B$ and row $k$ of $C$, the change and its inverse cancel when summing the two copies of a slot. If $v,w$ are the slot's column and row covectors there, the resulting bilinear form has coefficient matrix $v w^T+P^T v w^T Q^T$. This is nonzero whenever both covectors are nonzero, since the map $X\mapsto X+P^TXQ^T$ is invertible. For both seeds, all 48 slots have at least one such index. Hence this family needs at least 48 products with the stated slotwise regrouping. General channel changes, other rectangular schemes and cross-slot regroupings remain possible.

Run from this directory with Python 3 and a C++17 compiler.

```sh
c++ -O3 -std=c++17 monomial.cpp -o monomial.local
python3 replay.py ../baseline48.json ./monomial.local dps.local.json
python3 replay.py ../alternative/cloudroom-shear-2.json ./monomial.local shear.local.json
```
