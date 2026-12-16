# Fourth powers with an abelian kernel whose doubles are central

Write J₀ for the [split Heisenberg intermediate group](../../heisenberg.md) and J₁ for [its Schur twist](../README.md). Each is an extension of Q=V⋊S by a central involution t, with V=Mat₂(F₄) and S=SL₂(4). The subgroup over V is the same extraspecial group B in both cases. The square of a preimage in B of a matrix with determinant d is t raised to f(d)=Tr(ωd). All 2-elements of either J have order dividing four.

Let E→J have abelian kernel M of exponent dividing four. Suppose all lifts of bad elements have fourth power one; bad means a 2-element whose image in Q is outside the invertible additive matrices. Assume 2M is central in E. **Conclusion: every lift of every invertible additive matrix has fourth power one.** The centrality argument below is needed for the determinant-one test. A separate test treats the trace-zero determinant, whose lifts can have order eight on order grounds alone.

### Fourth powers are constant at each determinant

For every rank-one matrix u there is an element g outside B with g² over u. Indeed choose a transvection h with the column line of u as its fixed line, then solve (1+h)v=u. The Schur twist only changes the central bit of the resulting square. Both g and tg are bad, of order at most four. The fourth-power laws for all lifts imply both four-term norm operators vanish on M. Subtracting gives g(1+g²)(t−1)M=0. The group (t−1)M has exponent two because t fixes 2M. Hence g² fixes (t−1)M. The squares so obtained generate B: rank-one matrices span V, and two of their images have symplectic commutator pairing one, giving t in the generated subgroup.

Use the two endomorphisms λ₁=t−1 and λ₂=2 of M. Their kernels are normal in E. The two quotients Eᵢ=E/ker λᵢ have elementary kernels λᵢM above J, both central over B by the preceding argument and the hypothesis on 2M. Let Tᵢ be the inverse image of 〈t〉 in Eᵢ. It is central over B and elementary abelian. For completeness, the symplectic perpendicular space of any base vector contains two vectors of pairing one. Their lifts commute with the given vector's lift modulo the central kernel, so their commutator, a lift of t, commutes with it. To show the square of this lift of t is one, take a rank-one vector a with partner b of pairing one. Its lift has central square in the kernel, so [A,B']²=[A²,B']=1. Other lifts of t differ by a central element of order at most two.

Squaring over B thus gives well-defined quadratic maps V→Tᵢ. Each vanishes on rank-one u because a bad lift of g squares to a lift of u, and its fourth power is one. As shown in the [quadratic-map argument](../../heisenberg.md), these maps have the form Lᵢ(det v) with Lᵢ additive. In detail, vanishing on both single-column subspaces leaves a binary bilinear cross term P(a,b). Vanishing at (a,a) makes P symmetric, and polarizing P(a,ca)=0 gives P(a,cb)=P(ca,b). Thus P factors additively through the exterior square of F₄² over F₄.

Fix a lift τ of t in E. For a lift X of v, write X²=τᶠ⁽ᵈ⁾m. The square map in Eᵢ gives λᵢm=Lᵢ(d)−f(d)τᵢ, with τᵢ the image of τ in Tᵢ. Consequently both (t−1)m and 2m depend only on d. In the additive group M,
```
X⁴ = f(d)τ² + 2m + f(d)(t−1)m.
```
This value depends only on the determinant, including when f(d)=0. Conjugation preserves the determinant, so the fourth power is central. It has order dividing two: X² lies over either 1 or t in J, both bad. No equality between different determinants is assumed.

For J₀, the hypothesis on 2M already follows from the fourth-power laws. A bad involution v acts trivially on 2M by its norm equation 2(1+v)M=0. The rank-one lifts generate B and the pure transvections generate the complement S. For J₁ the argument still puts B in the kernel of the action on 2M. If |2M|≤8, the residual S-action is trivial, since S is simple and GLᵢ(2) for i≤3 has order prime to five.

### A raw modulus-four certificate

The [search](search.py) uses a Cayley graph with three right generator edges at each coset of a subgroup of order five. Its 6,144 vertices have 18,432 directed edges. The first generator lifts the identity matrix in the additive base. The [group model](build.py) implements the same triangle generators of S for J₀ and J₁, and adds the cocycle of the double cover SL₂(5) only for J₁. The [separate verifier (by the author)](verify.py) instead carries matrices in SL₂(5), and chooses lexicographically minimal coset representatives. Certificate words use 0,1,2 for generators and a,b,c for their inverses.

For a record [c,u,w] in `fourth`, start at the coset reached by u and traverse w⁴ with coefficient c. The verifier checks whether w gives the chosen target word or a bad element. For [u,w] in `doubled_identity`, the word w must be the identity in J. Traverse w with coefficient two at each of the starting cosets represented by 1 and u. Reverse directed edges count with negative sign. The sum of all edge coefficients vanishes modulo four, while the total coefficient on the target fourth powers is odd.

To interpret this identity, transfer each quotient edge to the sum of its five lifts in the full Cayley graph of J. Given a choice of the three lifts in E, the cycles with coefficients modulo four evaluate in M, since M is abelian of exponent dividing four. The value of a closed-word lift starting at another group vertex is conjugate to its value at the identity. A bad fourth power therefore contributes zero. A doubled identity-word contributes the same value at each vertex, since that value belongs to 2M. The two terms in its record cancel, their sum having coefficient four. Each target traversal gives five equal copies of the central target value, which has order dividing two. The odd coefficient sum and vanishing edge vector force the target value to be zero.

In the computation, spanning-tree edges are omitted only during the search. Doubled legitimate rows are first eliminated over F₂ to get a binary quotient of the even layer. Lift the resulting linear quotient map entrywise from F₂ to ℤ/4. Use its independent columns as pivot slots. For an actual row x with vanished double, the lifted map takes x to even coordinates, so division by two in those slots, alongside the remaining low bits of x, gives ordinary binary coordinates for x modulo the even relations. The kernel consists precisely of the known doubled rows. Final elimination in these coordinates is used only to find a relation; the verifier checks actual words on all directed edges without this reduction.

### Results

For each intermediate J there are two independent targets. The determinant-one word is the first free generator. The trace-zero test uses a word for diag(ω²,1) at central bit zero; its determinant is encoded by 3. The verifier checks the matrix determinant. Constancy of the fourth power at each determinant extends the conclusion from this specific lift to every lift above that determinant. The remaining determinant ω is interchanged with 1 by squaring field entries and scaling one column by ω. The automorphism lifts to J₀ and J₁ as proved and checked in the [Schur twist calculation](../README.md). Pullback preserves all hypotheses.

| Intermediate | Determinant | Fourth-power records | Sum of target coefficients | Doubled identity-word pairs | Certificate |
|---|---|---:|---:|---:|---|
| J₀ | 1 | 9,163 | 2,267 | 19 | [records](dependence-0.json) |
| J₁ | 1 | 9,078 | 2,345 | 20 | [records](dependence-1.json) |
| J₀ | ω² | 9,163 | 1 | 20 | [records](dependence-0-det3.json) |
| J₁ | ω² | 9,243 | 1 | 24 | [records](dependence-1-det3.json) |

Every row of the table was replayed on all 18,432 raw directed edges. Each trace-zero identity contains just one target record and no other good-element fourth powers. The four results rule out the proposed order-eight separation with the stated abelian intermediate kernel. They do not classify other intermediate groups or unrestricted kernels.

Run from this directory with Python 3. The search chooses 18,000 bad fourth-power rows and 18,000 doubled identity-word comparisons from seed 2050. The sampled even rank is 12,280 out of 12,289. The remaining nine coordinates suffice for these membership proofs. No completeness assertion about the sampled even relations is needed.

```sh
python3 -B verify.py 0
python3 -B verify.py 1
python3 -B verify.py 0 dependence-0-det3.json
python3 -B verify.py 1 dependence-1-det3.json
```

Regenerate any certificate with `python3 -B search.py TWIST DETERMINANT`, taking TWIST equal to 0 or 1 and DETERMINANT equal to 1 or 3. Each `search-*.txt` records the corresponding run, and each `verified-*.txt` records the independent raw check.
