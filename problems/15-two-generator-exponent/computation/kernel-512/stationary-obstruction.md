# Seven kernel presentations at order 7,864,320

At this exact order, only seven presentations from the [kernel construction](README.md) survive the following necessary conditions. The existence of an extension giving a counterexample remains open. The cases are specified by the order of the moved factor $M$ and the SmallGrp identifier of the fixed factor $C$ of order 32.

| Moved factor | Possible fixed-factor identifiers |
|---|---|
| Elementary abelian of order 16 | 38, 48 |
| Extraspecial minus type of order 32 | 11, 15, 42, 43, 44 |

Each listed pair has one amalgamation up to the fixed-factor automorphisms used by the enumeration. These are upper bounds before any further identification.

## Characteristic sections

A counterexample at this order would be of least possible order. Thus every proper subgroup has smaller exponent. Choosing one maximal-order element at each prime generates the group $G$, since their subgroup already has full exponent. In particular **every 2-group quotient of $G$ is cyclic**. Write $K$ for its pure order-512 kernel above $Q=V\rtimes S$, and choose an element $g$ of order five above a generator of a Sylow five subgroup of $S$. Such a lift exists by Sylow surjectivity. Its image normally generates $Q$: its conjugates generate the simple complement modulo $V$, and commutators with the base fill $V$ since it has no fixed vectors there.

For any characteristic section of $K$ on which $g$ acts trivially, the image of $G$ acting on the section equals the image of $K$, since the kernel of the action maps onto $Q$. It is therefore a cyclic 2-group. If $K$ acts trivially on this section, so does $G$. In particular any characteristic quotient of $K$ fixed by $g$ is abelian, since its inner automorphism group is cyclic.

After the [moving exclusions](moving-obstruction.md) and [extraspecial check](extraspecial.txt), take the stationary description $K=MC$, with commuting factors, $C=C_K(g)$ and $M\cap C=\Phi(M)$. Put $F=\Phi(K)=\Phi(M)\Phi(C)$; by hypothesis $g$ fixes $F$ pointwise. Thus $K/C_K(F)\cong C/C_C(\Phi(C))$ must be cyclic. Also $Z(K)\cap F$ is pointwise fixed by $G$. If it contains two independent involutions, at least one of their lines misses the order-two subgroup of a maximal lift. Quotient by that line retains the maximal order and all odd exponent factors. Any witness in the smaller quotient lifts to a witness in $G$, a contradiction.

When $M$ is nonabelian, $Z(M)=\Phi(M)$: its polar radical on the irreducible four-dimensional order-five module must be zero. Hence $Z(K)=Z(C)$ is fixed pointwise by $g$ and $G$, and the same descent applies to the entire center. This eliminates every $|M|=64$ presentation, since its two independent amalgamated involutions are central. For elementary $M$, $K=M\times C$ and $g$ fixes $K/\Omega_1(Z(K))$, forcing $K'$ into that elementary central subgroup. In all cases $M$ lies in the second center $Z_2(K)$, so $g$ fixes $K/Z_2(K)$. The latter is abelian and $K$ has class at most three.

## Final tests used in the count

For elementary $M$, the [short central quotient](../../small-central-quotient.md) and [involution subgroup descent](README.md#necessary-filters) apply directly. There are also two fixed factors with center of order two and class two. They are extraspecial of order 32. Put $c=K'$ and $T=K/Z(K)$. Then $G$ fixes $T$ pointwise by the characteristic-section argument; the base fixes $A=Z(K)/c$ by the four-dimensional fixed-space test. The [polarized fourth-power calculation](../../order-128-kernels.md#the-norm-obstruction-with-a-larger-elementary-direct-factor) applies with this four-dimensional $T$. Indeed collection in the extraspecial factor gives a central binary bilinear correction on $T$, irrespective of its dimension. With $T$ fixed, the four copies of any element in the norm have the same $T$-coordinate and their six bilinear corrections cancel. The block identity in that proof holds for every $t\in T$, forcing each translation automorphism to square to the identity. Its lift squares into the elementary center, excluding order eight.

For $|M|=32$ and fixed factor of class at most two, the cases left by the characteristic-section tests have fixed-factor identifiers 1, 17, 38, 49 and 50. For 49 and 50 the central product is extraspecial of order 512, already excluded. In the other three cases $C$ is cyclic or $C/Z(C)$ is elementary of order four, with cyclic center. Thus $K/Z(K)$ is elementary of dimension four or six. Its commutator pairing has values in the unique central line and zero radical. Since $G$ fixes the center, any induced automorphism acting trivially modulo the center changes lifts by a homomorphism from the central quotient to that line. Every such map is inner by nondegeneracy. The outer image consequently embeds in the symplectic group on the central quotient. Since the base fixes the center, it must act faithfully in the outer group by the [full-base criterion](../kernel-256/README.md#outer-action-tests). Its normalizer induces $S$, requiring a divisor $2^8|S|$ with 2-part $2^{10}$. The symplectic groups in dimensions four and six have 2-parts $2^4$ and $2^9$. This excludes the other three cases.

## Reproduction

Run `gap -q -r --quitonbreak stationary-count.g` in this directory. The [counting script](stationary-count.g) works on the fixed factors and their ordered central amalgamations. Its [output](stationary-count.txt) records the surviving identifiers and counts each rejection at the first applicable test. The 294 stationary presentations divide into 44, 95 and 155 according to moved-factor order. An [independent replay on the constructed groups](stationary-center.g) verifies the first column of exclusions, respectively 22, 79 and 155. [Constructed-group output](stationary-center.txt)

Nazeeh Abdul-Hadi selected the problem and verification requirements. OpenAI Codex developed the exclusions and GAP replays. The count is computational; the extension obstructions are written proofs.
