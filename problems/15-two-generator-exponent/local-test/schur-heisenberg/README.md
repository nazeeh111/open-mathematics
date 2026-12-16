# The Schur twist of the Heisenberg intermediate group

**Result.** Let E map onto the Schur-twisted intermediate group J₁ below, with elementary abelian 2-kernel. If the preimages of every bad element have fourth power one, every preimage of an invertible base matrix also has fourth power one. Thus this extension cannot produce the desired order-eight lift.

Let U=F₄², V=U⊕U and S=SL₂(4). With ω²=ω+1 put f(a,b)=Tr(ω det(a,b)). The Heisenberg group B has underlying set V×F₂ and law
```
(a,b,r)(c,d,s) = (a+c,b+d,r+s+f(a,d)).
```
The central involution t=(0,0,1) generates its center. The Schur cover SL₂(5) acts on B through S by acting on its two columns. Set J₁=(B⋊SL₂(5))/〈(t,−I)〉. It fits into a central extension of Q=V⋊S by 〈t〉. An element is bad if it has 2-power order and its image in Q lies outside the invertible additive matrices. The 2-elements of J₁ have order dividing four. Indeed a nontrivial involution of S has 1+h of rank one, so a square above h has rank at most one modulo t; squaring again is trivial. Over the additive base a lift has square t raised to Tr(ω det v). These facts also explain why trace-zero determinants cannot produce an order-eight element after adjoining an elementary abelian kernel.

### The Schur twist preserves centrality of the fourth power

The following argument adapts the [untwisted Heisenberg calculation](../heisenberg.md). Let M=ker(E→J₁) and put D=(1+t)M in additive notation. For each rank-one u there is a transvection h with fixed line the column space of u, and a matrix v with (1+h)v=u. Choose g above (v,h). The Schur twist changes the central coordinate of g² but its projection is still u, so g and tg have fourth power one and both are bad. Varying their lifts by m∈M forces both four-term norm operators to vanish on M. Their difference is g(1+g²)(1+t), so g² fixes D. These squares generate B: their images span V, and two of them have nonzero symplectic pairing, hence commutator t. Thus B fixes D pointwise.

In E'=E/ker(1+t on M), the kernel over J₁ identifies with D and is central over B. Every lift of t in E' is central over B as well. For a given vector x in V, its symplectic perpendicular space contains a pair of pairing one, since V is nondegenerate of dimension eight. Commutators of lifts of those two vectors with a lift of x are central elements of D. Their commutator therefore commutes with that lift of x, and all lifts of t differ from this commutator by an element of D. Such lifts of t have square one: choose a rank-one vector a paired nontrivially with b. For lifts A,B' in E', A² lies in D and [A,B'] is central over B, so [A,B']²=[A²,B']=1.

Consequently the preimage T of 〈t〉 in E' is elementary abelian and central over B. Squaring on the preimage of B defines a quadratic map V→T independent of lifts. It vanishes on a rank-one vector, since the square of a bad lift lies above that vector and its own square is one. Such a quadratic map is L(det v) for an additive map L on F₄. Indeed it vanishes on the two pure column spaces, leaving a binary bilinear cross term P(a,b). The identity P(a,a)=0 implies symmetry, and polarizing P(a,ca)=0 gives P(a,cb)=P(ca,b). The alternating form then factors additively through the F₄-exterior square of U.

Fix a lift τ of t in E. If Tr(ω det v)=1, any lift X of v satisfies X²=τm. Write τ' for the image of τ in E'. The square of the image of X in E' is τ' plus (1+t)m in T. In E the fourth power of X is τ²+(1+t)m in M. Thus X⁴ depends only on det v. Conjugation acts on V by left multiplication in S, preserving determinant, so X⁴ is central in E. This proof covers both central bits over v.

### Certificate for determinant one

The three generator letters 0,1,2 stand for the identity matrix as a translation, and lifts in SL₂(5) of the standard S-generators encoded by 69 and 45. The lifts have rows (0,1),(4,0) and (0,4),(1,4), respectively. Their product generates a subgroup K of order five. In the coset graph K\\J₁ each vertex has three labeled, directed edges given by right multiplication. There are 6,144 vertices.

A [certificate](dependence.json) record is a pair of positive words (u,w). Starting at the identity coset, follow u to the starting vertex, then count the edges of the closed walk w⁴. There are 5,373 bad words and 777 target words, each target word the single letter 0. Every one of the 18,432 directed edges has even total multiplicity. These are equalities of binary chains.

To see the implication for E, choose arbitrary lifts of the three generators, including the proposed target lift. The binary cycle space of the full Cayley graph evaluates in M because M is elementary abelian: the kernel of the free presentation map has mod-two abelianization equal to this cycle space. Transfer each coset edge to the sum of all five edges above it in the full graph. A bad fourth-power cycle evaluates trivially because the associated element of E has fourth power one, as do its conjugates. A target cycle gives five conjugate copies of X⁴; centrality and oddness of five make this equal to X⁴. All transferred edges cancel. The odd count of target terms therefore gives X⁴=1. The argument works for arbitrary lifts and hence rules out the entire determinant-one orbit.

### The other trace-one determinant

Field squaring on S lifts to conjugation of SL₂(5) by the F₅-matrix with rows (1,1),(1,4). The verifier checks compatibility on all 60 projective representatives. Square the field entries of both columns of V and multiply the second column by ω. This sends det v to ω(det v)² and preserves the B-cocycle since Tr(ω²d²)=Tr(ωd). Together these maps preserve the semidirect product action and (t,−I), and give an automorphism of J₁. They interchange the two trace-one determinants 1 and ω. Pulling an extension back along this automorphism proves the same exclusion for determinant ω.

### Replay

```sh
python3 -B verify.py
python3 -B search.py
```

[The separate verifier (by the author)](verify.py) builds the Schur cocycle from a section of projective matrices over F₅, uses lexicographically least coset representatives, and reads actual path words. It checks the full edge parity without elimination. [The search](search.py) uses SL₂(5) matrices directly, with central signs absorbed into the matrix coordinate, and a different coset numbering. Its deterministic sample found the dependence at 12,000 bad rows after adjoining the centrality differences. The [search record](search.txt) and [verification output](verified.txt) are included. Certificate SHA-256 is `80816e9e95256d1814fd6d67939a9524348effb23c5d5ed8600eda642bbcb291`.

This excludes elementary abelian extensions of this intermediate group with the stated power laws. The universal exponent question remains open.
