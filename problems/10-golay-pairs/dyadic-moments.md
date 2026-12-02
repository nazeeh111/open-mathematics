# Agreement constraints from four roots of unity

Let a binary aperiodic Golay pair have even length $n$ and let $e=v_2(n/2)$. The [signed-row reduction](paper.pdf) gives disjoint ternary polynomials $A,B$ with constant norm $n/2$, on the supports $U=S\setminus T$, $V=S\cap T$ of the two agreement selectors. For either **unsigned** support indicator, its order at $1+z$ over $\mathbb F_2$ is at least $\min(4,e-1)$ when $e\ge2$. Thus:

| Divisibility of $n$ | Required parity for each of $U,V$ |
| --- | --- |
| $8\mid n$ | Its size is even. |
| $16\mid n$ | Its counts at even and odd indices are both even. |
| $32\mid n$ | Its four counts modulo four have the same parity. |
| $64\mid n$ | All four counts modulo four are even. |

To prove the table, let $x_0,x_1,x_2,x_3$ be the four signed sums of coefficients of $A$ in the corresponding residues modulo four. These have the same parities as the counts in $U$. Write $a_+=A(1)$, $a_-=A(-1)$ and $a_c+i a_s=A(i)$. Use corresponding letters for $B$. At each real root we have $a_\pm^2+b_\pm^2=n/2$. At the fourth root the sum of the four squares $a_c^2+a_s^2+b_c^2+b_s^2$ also equals $n/2$.

* If $e\ge2$, both real-root coordinates are even since a sum of two squares divisible by four has even summands.
* If $e\ge3$, all four coordinates at $i$ are even: four squares divisible in sum by eight cannot contain any odd squares (reduce first modulo four and then modulo eight). Hence $x_0-x_2$ and $x_1-x_3$ are even.
* If $e\ge4$, the real-root coordinates are divisible by four. After dividing the four coordinates at $i$ by two, their squares still sum to a multiple of four. All four quotients thus have the same parity. Therefore $a_c+a_s\equiv0\pmod4$, and $2(x_2+x_3)=a_+-a_c-a_s$ is divisible by four. Together with the preceding line this proves equality of the four parities.
* If $e\ge5$, the four coordinates at $i$ are divisible by four by applying the eight-divisibility test a second time. At the real roots $a_+,a_-$ agree modulo eight and are multiples of four. Indeed, at $e=5$ both are four modulo eight by the two-square equation divided by sixteen; at $e\ge6$ both vanish modulo eight. The even-index sum $(a_++a_-)/2$ and odd-index sum $(a_+-a_-)/2$ are consequently multiples of four. Their differences $a_c=x_0-x_2$, $a_s=x_1-x_3$ within those two groups are also multiples of four. Each $x_j$ is even.

The identical calculation applies to $B$. Reducing the indicators modulo $1+z^4=(1+z)^4$ now gives the stated orders. In particular the ordinary identity $ST=J_nV$ implies
$$
 v_{1+z}(S)+v_{1+z}(T)\ \ge\ 2^{v_2(n)}-1+\min(4,e-1).
$$
The [mirror-order bound](eightfold.md) gives $v_{1+z}(S),v_{1+z}(T)\le 2^{v_2(n)}-2$ and allows an even order only at that upper endpoint. Thus for **every** $32\mid n$ both agreement selectors have order at least five.

[DyadicMoments.lean](lean/DyadicMoments.lean) checks the strongest arithmetic step: given the three integer sum-of-squares equations for the real roots and the fourth root, with common norm divisible by 32, all four signed residue sums are even. It uses ordinary kernel reduction and integer arithmetic; the derivation of the spectral equations from Golay complementarity is given above. Run `lean -DwarningAsError=true DyadicMoments.lean` in the pinned Lean directory.
