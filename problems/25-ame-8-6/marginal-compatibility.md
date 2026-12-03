# An unrestricted six-site compatibility criterion

Fix a distinguished site 0. AME(8,d) exists if and only if there are **35 orthogonal projectors** $P_A$, one on each five-set A containing 0, with the following properties. Each projector acts on its own space and is extended by identities when multiplied.

1. For each $i\in A$, $\operatorname{Tr}_i P_A=I/d$. In particular its rank is $d^3$.
2. In each six-set U containing 0, the products $P_AP_B$ for distinct anchored five-subsets A,B of U all coincide, in both orders. Equivalently, writing H for the sum of the five lifted projectors on U, require just
   $$
   \operatorname{Tr}(H^3)=5d^4+120d^2 .
   $$

At d=6 this gives 21 scalar saturation equations once the individual five-site projector conditions are met. No restriction on the complex entries or on tensor symmetries is imposed.

## Necessity

Given an AME, take the support projector of its marginal on A. That marginal is $P_A/d^3$ by flatness of the complementary triple. This gives the one-site partial traces above. For two distinct five-sets A,B inside U, their erased triples X,Y outside A,B have union of size four. The range of the lifted $P_A$ on the eight sites is spanned by the vectors $E_X\psi$, with E ranging over the product Weyls on X. Indeed the Schmidt decomposition across X is flat of full rank and these $d^6$ vectors are orthonormal. Both the X and Y error families are subsets of the single orthonormal family of Weyl errors on $X\cup Y$. Their range projectors thus commute and their product projects onto the errors on $X\cap Y=U^c$. This depends only on U. Removing the spectator identities gives condition 2.

## Reconstruction

For any four-set T containing 0 form the product $K_T=\prod_{i\notin T}P_{T\cup\{i\}}$ on eight sites. Its factors commute by condition 2. In tracing out the four exterior sites, each exterior index occurs in only one factor, so the partial trace is the ordered product of their partial traces, $I_T/d^4$. Thus $K_T$ is a trace-one projector and determines a pure state with T flat.

If $T'=T-\{a\}+\{b\}$ is another anchored core, both stars contain $P_{T+b}$. For each $c\notin T'$ other than a, the six-site product identity gives $P_{T+b}P_{T+c}=P_{T+b}P_{T'+c}$. The state of $K_T$ is in the range of the left product and hence of $P_{T'+c}$. This puts it in every factor of $K_{T'}$, so the two rank-one projectors coincide. All anchored cores are connected by such one-site swaps. The common state has flat marginals on every anchored four-set, and purity supplies the complementary cuts. This also gives a direct reconstruction from any one star.

## A single scalar test per six-set

Write $P_i$ for the five lifted projectors. Each has trace $d^4$, and every pair has $\operatorname{Tr}(P_iP_j)=d^2$ by tracing the two sites occurring in only one factor. For distinct i,j,k,
$$
\|P_iP_j-P_iP_k\|_F^2=2d^2-2\operatorname{Re}\operatorname{Tr}(P_iP_jP_k).
$$
The real part is invariant under all six orderings. Expanding $\operatorname{Tr}(H^3)$ gives five single-index terms, 60 terms with two equal indices, and 60 ordered distinct-index terms. Thus the stated value is an upper bound. Equality makes every squared difference zero. For each triple, products with a common first index then agree, and taking adjoints shows the same for a common last index. These relations connect all six ordered products on the triple, and the triples connect all ordered pairs. Conversely condition 2 gives equality.

## Exact controls

At d=7 take the extended Reed–Solomon code of cubic polynomials evaluated on the seven field elements and at infinity (the leading coefficient). Every four evaluations determine the polynomial, so its uniform superposition is an AME. The code is Euclidean self-dual: evaluation on finite points cancels all low-degree terms of products, and at degree six the contribution is minus the product of the leading coefficients, canceled by infinity. Its supported X and Z checks on each five-set each form a line. On each six-set each pair of five-set lines spans the same plane, verifying all pair-product identities for their trivial characters.

As a negative control, change one five-set X-check character to a nontrivial character while retaining its Z-check. All one-site partial traces and pairwise commutations are preserved, since each nonidentity supported check has weight five. The induced plane characters now disagree in exactly three of the 21 six-sets. Thus commuting projectors alone do not suffice. Run `python3 marginal_compatibility.py` to check both controls.

The [nested QMDS projector description](https://quantum-journal.org/papers/q-2020-06-18-284/) supplies related background. The compatible family at d=6, or a proof that no such family exists, remains to be found.

## One bit of correlation in every five-site marginal at d=6

Identify each site arbitrarily with a bit and a trit. For each five-set let $\sigma=P_A/216$, with bit and trit reductions $b,t$. Then
$$
 b\preceq I/16,\qquad t\preceq I/27,\qquad
 \operatorname{Tr}[P_A(b\otimes t)]\le 1/2.
$$
In particular the five-site state and the product of its own marginals have trace distance at least one half, and the quantum mutual information between the five bits and five trits is at least one bit.

For the binary bound expand b in Pauli strings. Every proper marginal is flat, so $32b=I+X$ with all terms of X of weight five. Conjugation by the tensor power of the qubit spin flip (Pauli Y composed with complex conjugation) gives $I-X\succeq0$. For the ternary bound use $t\preceq 3 I_i\otimes\operatorname{Tr}_i t=I/27$. The general inequality follows for pure states from the Schmidt decomposition and Cauchy–Schwarz, and then for mixtures by addition. The rank-216 support of the joint state therefore has probability at most $216/(16\cdot27)$ in the product. Measuring this support gives the trace-distance claim. The marginal entropies are at least $\log_2 16$ and $\log_2 27$, while the joint entropy is $\log_2 216$. These bounds hold already for each admissible individual projector, before testing compatibility with its neighbours.

## A construction test using just four projectors

A smaller, asymmetric system is convenient for a direct search. Fix the core T of four sites and its exterior J. Use only the four projectors $P_i$ on $T+i$, one for each i in J, with condition 1 on all of their sites. Require them to commute after lifting. For each pair i,j in J and two-set R in T require
$$
 \operatorname{Tr}_{T\setminus R}(P_iP_j)=I_{R+i+j}/d^2,
$$
where the product inside the trace is formed on the six sites $T+i+j$. It suffices to keep one of each pair of complementary four-sets, giving 18 such tests.

Indeed their star product is a normalized pure projector by the trace argument above. Tracing all outside sites except i gives $P_i/d^3$, and tracing all except i,j gives $P_iP_j/d^2$. Thus the four local projector conditions supply the cuts with three core sites. The core cut is already perfect, and the 18 displayed tests supply all cuts with two core sites. Purity supplies every complementary cut. Necessity follows from the common Weyl-error basis argument. Every unknown in this formulation lives on five sites and every product test on at most six. The four projectors are sufficient input to reconstruct an actual solution if the tests pass.

## A cubic optimization over positive matrices

The symmetric criterion can drop the projector constraints altogether. For each of the 35 sets let $P_A$ range over **all positive semidefinite matrices** with $\operatorname{Tr}_iP_A=I/d$ for each of its five sites. These are compact convex feasible sets. Every such matrix is already a contraction by $P_A\preceq d I_i\otimes\operatorname{Tr}_iP_A=I$. They are nonempty since $I/d^2$ is feasible.

On each anchored six-set U write $H_U$ for the sum of the five lifted matrices. The same upper bound on $\operatorname{Tr}(H_U^3)$ holds throughout this larger domain. In detail, $\operatorname{Tr}(P_i^3)\le\operatorname{Tr}P_i=d^4$, and $\operatorname{Tr}(P_i^2P_j)\le\operatorname{Tr}(P_iP_j)=d^2$. For a distinct triple, Hilbert–Schmidt Cauchy–Schwarz on $P_i^{1/2}P_j$ and $P_i^{1/2}P_k$ gives
$$
 |\operatorname{Tr}(P_jP_iP_k)|^2
 \le \operatorname{Tr}(P_iP_j^2)\operatorname{Tr}(P_iP_k^2)\le d^4 .
$$
Equality in the total bound forces each single-index term to saturate. Its spectrum in [0,1] then makes each $P_A$ a projector. The reconstruction above applies without any further constraints.

Thus for d=6 the unrestricted existence question is equivalent to asking whether the maximum of $\sum_U\operatorname{Tr}(H_U^3)$ equals **226800**. There are 21 summands, each at most 10800. A feasible maximizer at that value yields the normalized pure state by the star product. An upper bound strictly below it would prove nonexistence. Compactness gives attainment but does not determine the maximum.

There is an exact lower bound of **182700** at d=6. Start each variable from a copy of the [explicit admissible five-site projector](flag_extension.md) and independently conjugate each by uniformly random products of single-site Weyls. This finite twirl preserves all one-site partial traces and averages each projector to $I/d^2$. On each six-set the single-index terms still sum to $5d^4$, and the two-equal-index terms are exactly $60d^2$. Independence makes each of the 60 distinct-index terms have mean $\operatorname{Tr}(I/d^6)=1$. The resulting mean is 8700 per six-set, so at least one feasible assignment attains the stated total lower bound. The interval between this and 226800 leaves the saturation question open.

## What saturation on just one six-set would imply

On one six-set U, saturation is equivalent to a pure six-site quantum code of dimension $d^2$ detecting all errors of weight at most two. With saturation the common pair product Q is a projector of trace $d^2$. If $P_i$ is the lifted projector omitting site i, tracing out i from $Q=P_iP_j$ gives the unlifted $P_i/d$. Any four-set omits at least one of the five allowed i, so $Q/d^2$ has every four-site marginal flat. Purify this state with a $d^2$-dimensional reference. For any erased pair, the pair and the reference have joint dimension $d^4$ and are complementary to a flat four-site reduction. Their joint state is therefore flat. In a code basis this says exactly that every two-site operator compresses to its normalized trace times the code identity.

Conversely, take such a code. For each allowed site i the vectors obtained by acting with the d² single-site Weyls on an orthonormal code basis form an orthonormal family. Their projector is $I_i\otimes P_i$, where the unlifted projector on the other five sites is $d\operatorname{Tr}_iQ$ by the Weyl twirl. Its required one-site partial traces follow from four-site flatness, using the same reference argument in reverse. For different i,j the two families have orthogonal nonidentity error spaces by two-site error detection, and their common identity-error space is the original code. Thus every pair product is Q. This only solves one six-set compatibility test. A global solution needs mutually consistent choices on all overlapping six-sets. For related code parameters see [Huber and Grassl](https://quantum-journal.org/papers/q-2020-06-18-284/).
