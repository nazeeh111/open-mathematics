# Target-preserving central quotients of the class-ten cover

Let $U'$ be the [finite upper cover](finite-images.md), with order $2^{268}$ and 12-dimensional elementary abelian tenth lower-central subgroup. Fix a nonidentity element $z$ in that subgroup. In the current quotient $P$, form $E=\Omega_1(Z(P))$, the elementary abelian subgroup of central elements of order dividing two. Choose a vector space complement to $\langle z\rangle$ in $E$, divide it out, and repeat using the image of $z$. Every step preserves the image of $z$ and class ten.

This stops with $\Omega_1(Z(P))=\langle z\rangle$. Every nontrivial normal subgroup $M$ of a finite 2-group has a nontrivial intersection with the centre: the conjugation action on $M$ has fixed-point count divisible by two. Such an intersection contains a central involution and hence contains $z$ in the terminal quotient. Thus every proper quotient kills the chosen degree-ten element. In particular, one explicit square-one pair with a nontrivial fourth power rules out that terminal group and all its further quotients as class-ten admissible candidates.

The [pruning script](monolith_probe.g) tests the elements of a polycyclic basis of the tenth subgroup, using deterministic complements. The optional `MonolithIndices` setting selects a subset and `MonolithTrialCount` permits further runs with randomized complements. The [defect script](monolith_defect.g) constructs verified square-one samples from marked involutions, powers of polycyclic generators, and randomly chosen conjugates and products. Any reported failure is checked exactly, including that its normal closure contains the target. A sample without a failure does not establish the pair law.

The twelve deterministic quotients have order exponents
`54, 52, 52, 55, 52, 55, 55, 54, 55, 52, 52, 54`.
Each has centre of order two, tenth lower-central rank one, and first elementary abelian lower-central layer at weight six. The largest such layer has rank 17 in every tested quotient. Direct affine fibre scans over the resulting bases of order at least $2^{35}$ are impractical.

The order-$2^{54}$ quotient from basis index 1 failed a sampled square-one pair test. GAP verified that the normal closure of the defect contains its degree-ten target, eliminating this quotient and every class-ten descendant of it. The order-$2^{52}$ quotient from basis index 2 passed 99,681 pairs from 447 square-one elements. Starting from its weight-six layer $A$ and iterating $A\mapsto \Omega_1(Z(C_P(A)))$ enlarges the normal elementary abelian layer to rank 26. The resulting base still has order $2^{26}$. The [projected fibre check](monolith_fibres.g) examines liftability by conjugacy classes in this base.

The projected base has 9,120 square-one conjugacy classes, of which 3,836 lift to square-one elements. These classes contain 381,404 projected elements. Even one check per unordered pair of liftable representative classes would require 7,359,366 checks, before resolving the simultaneous-conjugation double cosets within each pair of classes.

A narrower exact check of representative fibres against 28 square-one probes, including the four marks, finds a defect at check 4,061. In canonical monolith polycyclic coordinates the inputs have supports `[18,20]` and `[1]`. Their squares are the identity, their product has nonidentity fourth power, and the normal closure of that defect contains the degree-ten target. Thus monolith 2 also fails the pair law, despite passing the earlier sampled checks, and every further quotient of it that satisfies the law has class at most nine.

## The explicit defect does not lift to the class-eight supplement

The [defect replay](monolith_lift.g) verifies the two polycyclic words directly. Let $P_8$ be the exact class-eight quotient of $G_4$, obtained here from $U'$ by killing $\gamma_9(U')$. Let $Q$ be monolith 2 and let $K$ be the kernel of the induced map $P_8\to Q/\gamma_9(Q)$. The image of $\ker(U'\to Q)$ in $P_8$ equals $K$. The two groups have the same lower-central ranks through weight three, so $K\subseteq\gamma_4(P_8)$.

Take a selected lift $a$ of the first input to $P_8$. The verifier finds $a\in\gamma_3(P_8)$ and a nonzero weight-seven square. Put $K_5=K\cap\gamma_5(P_8)$. Enumerate the 1,024 cosets of $K_5$ in $K$, choosing a representative $k_4$ for each. With the coset fixed, a further correction $k_5\in K_5$ changes $(a k_4)^2$ by $[k_5,a]$. Indeed $K_5$ has exponent two in class eight, it commutes with weight four, and $[K_5,a]$ is central. The map $k_5\mapsto[k_5,a]$ is a homomorphism, so evaluating subgroup generators gives its entire image. The verifier finds no coset whose square can be canceled by that image.

Therefore the first input has no square-one preimage in $P_8$ over $Q/\gamma_9(Q)$, and in particular no square-one preimage in $U'$. The marked subdirect product with $P_8$ excludes this specific pair defect. Admissibility of that larger subgroup remains unverified.

To reproduce the deterministic sizes, sampled test, affine defect scan and targeted lift test, run the corresponding GAP scripts with the ANUPQ setup described in [the finite-image proof](finite-images.md).
