# A uniform interval for the rank polynomial

**Theorem.** Write Z(P) for the sum over the order ideals of a no-return exchange history of q to the power of total participation cost. Write Z_n for the canonical value and c_s=2(s²−1)/3, p_s=2c_s+2. See [first differences](first-difference.md) for notation and the hierarchical family. For every power of two n, for every real 0<q≤1/2 and every history P on n couples, either P is hierarchical, or

    Z_n−Z(P) ≥ q^(c_n)/2.                                                 (1)

Consequently the canonical profiles maximize the actual ordinary men’s rank polynomial (sum of q to the sum of zero-based ranks over stable matchings) on this same interval, by the rotation argument. The same maximum and equality conditions hold at q≥2 by the reverse argument below. This does not compare the unweighted counts at q=1.

## Common bounds and notation

Put R=(1−q²)^(−1/2), τ=(1−q⁴)^(−1/2). A history on m couples has width at most m/2. Partitioning into at most floor(m/2) chains and using cost at least two per event shows Z≤R^m. A subfamily of ideals required to contain a given downset of cost d contributes at most q^d R^m, by deleting the downset. On m even, if the minimal elements are a full layer of swaps, Z≥(1+q²)^(m/2).

Also write z=1+q² and x=q². Define

    W_s=Z_(2s)−Z_s²,      α_s=W_s/Z_s²,      E_s=(5s²+4)/3 for s≥2,   E_1=2.

The canonical middle transition gives W_s≥s q^(p_s) by the s ideals minimally selecting one crossing swap. Define d_s=s²+c_s for s≥2.

In any decomposition into disjoint prefix blocks and then a suffix T, fix a suffix ideal J. For every prefix block the required set of men consists of the actors of J in that block. Its prefix ideals must contain all events incident with those men, and that suffices, by generation of the order on each man’s chain. Thus after division by the product of the prefix counts the weight is

    q^(cost J) times the product of required-ideal counts divided by the respective prefix counts.      (2)

For a single hierarchical block of size s a nonempty requirement gives a ratio at most q^(c_s) by the formula for L_s on one man in the first-difference proof, since the product of Z_d for d=1,2,...,s/2 by doubling is at most Z_s. In fact for s≥2 this ratio is at most q^c_s/(1+q²), by using Z_2=1+q² and Z_(2u)≥Z_u². Another bound, applicable to any even prefix with an initial full layer of swaps and least required cost d, is τ^m q^d for block size m.

Call a suffix ideal connected on its blocks if the graph on the blocks it touches, joining two blocks when some event touches both, is connected. Distinct components use disjoint blocks and split the ideal into ideals. Conversely ideals on disjoint block sets can be united. This gives multiplication of (2) over components.

## Two equal blocks

Consider two hierarchical size-s initial blocks followed by a suffix on their 2s men. Let b be the number of men appearing in the suffix, θ=b/(2s), and W=Z(P)−Z_s². For s≥2 set h=s/2 and split both initial blocks into their two children. For each of the four pairs e of children on opposite sides, restrict the suffix to the downset of events whose inclusive past in the suffix uses only that pair. Prepend the two terminal h-round slots from those children. This gives a new two-block history P_e of order 2h. Call the original pair linked if two opposite, disjoint e have P_e hierarchical. In that case the suffix starts with a tree isomorphism matching of all s pairs, and both succeeding s-person histories have the prescribed two hierarchical h-block prefixes. Indeed the P_e histories are disjoint downsets after the early slots, with the prescribed early halves and hence with the corresponding late subtrees by the equality characterization. The remaining histories after these crossing swaps stay on separate sides, since the early blocks have exhausted their own partnerships. A man’s last event in a linked prefix has predecessor cost, including itself, at least

    2(c_s−c_h)+c_s = d_s.                                                 (3)

This follows from the external factors for the two touched h-nodes and the local canonical past at order 2h; one may use the event which is last for him in P_e. For h=1 that is just his crossing swap.

The auxiliary assertion at order 2s is as follows, with Δ=θW_s−W.

* For s=1 a nonempty suffix is the canonical swap. An empty suffix always has Δ=0.
* For s≥2 a nonempty unlinked pair has Δ≥θ μ q^(E_s), where μ=z² when s=2, μ=2 when s=4 and b<8, and μ=1 otherwise.
* For a linked pair, θ=1. Either it is hierarchical or Δ≥q^(c_(2s))/2. If s=2 improve this deficit to z q^10.

Prove the auxiliary assertion first at order 2s, using (1) and the auxiliary assertion at smaller orders. For a linked pair, write U,V for the histories after the crossing swaps. The first-difference argument at the final transition gives

    Δ = q^(2s²) (Z_s²−Z(U)Z(V)).

Only the choices with every crossing swap selected can differ. If both U,V are hierarchical the fixed children determine the correct trees. Otherwise (1) at size s proves the claim.

At s=2 at least one of the two possible terminal swaps is then missing, giving the improved estimate.

### Tracking first crossings

After the two initial blocks have run, a moved man always holds a woman of the other block, since he has met every woman in his own. In every suffix event equal numbers of men from the two sides make their first move, by conservation of the number of cross assignments. Pair those new actors arbitrarily at that event. This gives a fixed partial bijection f of size B=b/2, and any suffix ideal activates the endpoints of some subset of these pairs.

Given a nonempty r-subset of f with actor sets U,V, the weight of all such ideals, including prefix factors, is at most

    q^(2r) L_s(U) L_s(V) M_r²,

where M_r is any bound on the rank polynomial of a history on r couples. Indeed all first-move events of these actors are obligatory, as are their predecessors. If the resulting downset uses any other actors this support is impossible. Its cost is at least 2r. Run this downset. Any additional event in these ideals acts only within U or only within V, since no man can take a partner from his original block. The continuations restricted to those actors give two ordinary histories of size r. More precisely one takes the downset with whole residual past within U and likewise within V. For r=1 a contribution is possible only for a minimal swap. When all B pairs are initial swaps, selecting those r swaps leaves only separate histories in the two sides.

### The small two-block comparisons

For s=2 with B=1 one has W=q^6 and W_2=2q^6+q^8+2q^10+q^12, giving the claim with equality. For B=2, two minimal swaps would imply linkage. A unique minimum leaves at most three more events since there are just eight fresh edges. The remaining order has at most six ideals by width two. If the minimum is a swap, after that swap the two movers cannot swap again or with either idle man, and a swap of the two idle men would itself be minimal. Thus every further nonempty ideal has additional cost at least three. If the minimum is a four-cycle use its extra cost instead. Both cases give W≤q^6(1+5q³), hence Δ≥z²q^8 since 5q³≤1.

For s=4 divide W by q^22. For a nonempty subset of one side meeting i of its two children, L_4=q^(8+2i) z^(2−i). In the four support sizes r=1 to 4 the canonical contributions, in these units, are

    4z²,    2xz^4 + 4x³,    4x^4 z²,    x^5 Z_4².

Indeed a pair of men from the same child on one side maps to such a pair on the other side. Each then permits one later swap per side. Three men expose one child per side. For an arbitrary suffix use M_1=1, M_2=z, M_3=R² by width one and M_4=Z_4 by induction. The first term is at most Bz². For B=1 there are no other terms. For B=2 the second term is at most xz^4 and there are no others. For B=3, there is at most one sibling pair per side, so the second is at most xz^4+2x³z² by Cauchy–Schwarz on the two lists of boundary values. The third is at most x^4 R^4. These bounds give a deficit of at least (B/4)·2x³ from B/4 of the canonical sum, as required since E_4=28. For example at B=3 it suffices that z^4/2≥(2z²−3/2)x²+x³R^4, which holds at x≤1/4.

For B=4, Cauchy–Schwarz gives at most 2xz^4+4x³z² at r=2. At r=3,4 the bounds are 4x^4 R^4 and x^5 Z_4². The possible excess of these three bounds over the last three canonical terms is at most

    4x³(z²−1)+4x^4(R^4−z²) ≤ (3/4)x².

Indeed both bracketed differences increase with x, so divide by x² and check x=1/4. An absent minimal swap loses at least z² at r=1. With all four swaps, if f does not carry siblings to siblings the two sets of sibling pairs are disjoint, and the second bound improves by 2xz²(z−x)². Otherwise the partner trees align. For an unlinked pair at least one corresponding sibling set fails to allow both later swaps, and the second bound improves by xz²(z²−z)≥x². In every case the deficit is at least x³. This gives the stated estimate.

### Larger two-block comparisons

Now s≥8, h≥4. Each nonempty suffix ideal touches both initial blocks. By the formula for L_s, factor out q^(s²) Z_h^4 and use (2) with the four h-children as blocks (and with just T as the suffix). The factor is exact because each touched size-s block forces its earlier halves and the middle swaps. An ideal on just two children must use an opposite-side pair e. Let b_e be its channel’s total number of suffix actors, that is, the number in the whole suffix of P_e. Put θ_e=b_e/(2h), and write W_e and Δ_e for the two-block quantities in P_e. Channels have disjoint actors, since a shared actor would make events comparable and no nonempty suffix ideal on just one child is possible. Set λ_e=W_e/Z_h². In these units the sum is

    W/(q^(s²) Z_h^4) = ∑ λ_e + ∑_{e,e' opposite} λ_e λ_e' + H,

where opposite pairs are unordered, and H counts connected suffix ideals on at least three children. The canonical sum in the same units is at least 2α_h+α_h² by selecting ideals on the two disjoint canonical channels. Induction gives λ_e≤θ_e α_h. Since ∑b_e≤b and θ_e θ_e'≤(θ_e+θ_e')/2, we obtain

    Δ/(q^(s²) Z_h^4) ≥ (b−∑ b_e)α_h/(2h) + ∑Δ_e/Z_h²
                          + (θ−∑_{opposite} θ_e θ_e')α_h² − H.            (4)

We require a right side at least θ q^(2p_h)/Z_h^4 since E_s=s²+2p_h.

* If some actor is missing from the channels, the missing number is at least two by the first-crossing observation, applied also in each channel. Thus the first term on the right of (4) multiplied by Z_h^4 is at least q^(p_h) Z_h². Every component counted by H has at least three required prefixes, giving ratio factors at most q^(3c_h)/z³. A single minimal event meeting three children has length at least four by alternation between the original sides, so there are at most h such events of length four or more. For two or more events use the chain partition on 4h men. At l events there are at most as many ideals as weak compositions of l into 2h parts. Taylor's formula at q² for (1−x)^(−2h) gives

      H ≤ q^(3c_h+4) [ h + h(2h+1) R^(4h+4) ] / z³.

* Otherwise every man in the suffix has his first event in a channel. Suppose some nonempty channel is unlinked. Write w_e=b_e/2 and let S be the sum of w_e over unlinked nonempty channels. We have S≥1. The second term of (4) times Z_h^4 is at least S q^(E_h) Z_h²/h. For a channel with 0<w_e<h we have this saving with its own w_e, multiplied by ν=2 when h=4 and ν=1 otherwise.

  For a connected choice touching exactly three children there are at least two activated channels meeting at a child. Here activation means selection of at least one suffix event in a channel. Every touched child belongs to an activated channel by the first events of its actors. Each of the adjacent channels is partial and supplies a minimal event, minimal in the whole suffix. There are at most w_e choices of such an event. The sum of w_e w_f over adjacent pairs is at most h/2 times S₀, the sum of the partial w_e. Indeed w_e+w_f≤h at the shared child, and each channel has two neighbors. Delete the two chosen minimal events and use the width bound on 3h men. For four touched children there must be two opposite activated channels, with at most h² choices of the two minimal events in total since ∑w_e≤2h. Use the width bound on 4h men. Thus

      H ≤ (h S₀/2) q^(3c_h+4) R^(3h) / z³ + h² q^(4c_h+4) R^(4h) / z^4.

  When using the width argument on three children, one first restricts to the downset whose inclusive past stays within those children. Divide the first error by the saving from partial channels if present, and the second and target by the saving from all unlinked channels.
* All nonempty channels are now linked. They use their children completely. If there is just one, H=0 and the third term in (4) suffices, using W_h≥h q^(p_h). If there are two, at least one is linked but nonhierarchical, since the parent is unlinked. Thus h≥2 and the second term multiplied by Z_h^4 is at least q^(c_(2h))/2. Each connected ideal contributing to H must involve both pairs, hence an event crossing them. Its first crossing in a fixed linear extension uses a man from each pair. Each of those men has already completed all his prefix events in that pair, since the channels are downsets. Apply (3) at scale h. There are at most (2h)² choices of a pair of actors at such a crossing. For each choice the first event of each actor outside his own channel is fixed, as it must be this first crossing. In the history on four h-blocks, the forced downset costs at least 2d_h+2. Deletion gives Z_h^4 H≤(2h)² q^(2d_h+2) R^(4h). The last inequality below suffices.

Here are the three sufficient elementary comparisons, after division by the indicated powers. The first and second include the target deficit, whose exponent is 2p_h before restoring q^(s²).

    R^(2h) q^(c_h+2) [ h + h(2h+1) R^(4h+4) ] / z³ + q^p_h ≤ 1,
    h² q^((h²+2)/3) R^(5h) / (2ν z³) + h³ q^(h²) R^(6h) / z^4 + h q^(h²) ≤ 1,
    4h² q^((2h²+4)/3) R^(4h) + q² ≤ 1/2.

For example 3c_h+4−E_h=(h²+2)/3 and 4c_h+4−E_h=h². Each term increases with q since the powers of R pay for the denominators z, using R²/z=1/(1−q⁴). At h=4, q=1/2, the respective left sides are below 0.26, 0.59, 0.41. On doubling h≥4 each nonconstant term in h decreases. Polynomial factors including the change to ν grow by at most eight, powers of R by at most R^(6h), and q powers gain at least h². Indeed 8(4/3)^(3h)2^(−h²)<1 at h≥4. This proves the auxiliary assertion.

## Decomposition of an arbitrary history

Start with singletons. Whenever two current equal hierarchical prefix blocks and the whole suffix restricted to them (all events whose inclusive suffix past stays within the pair) form a hierarchical block, merge them and place this downset in the prefix. Stop when no such pair exists. A single remaining block is hierarchical. Next combine every linked pair of equal size, including its entire two-block suffix downset in the new prefix. No two such pairs overlap, since each has used all its men. The remaining blocks are of the following types.

* Ordinary s, size s, with activation cost at least c_s.
* Linked s, size 2s, with activation cost at least d_s for s≥2, and prefix count at most Z_(2s)−q^(c_(2s))/2.

If there is now just one linked block, (1) has already been proved. In the other cases every nonempty suffix ideal has at least two blocks. For two ordinary blocks of the same size the restricted suffix and prefix are unchanged by combining disjoint linked pairs, and no such ordinary pair is linked. Removing downsets on disjoint actors does not expose new pair-restricted events. A predecessor path entering the two-block actor set from outside still contains an event meeting that set and its complement.

Use (2). First consider connected components confined to two equal ordinary size-s blocks. They form a weighted matching sum on these blocks, with edge weights λ_e=W_e/Z_s² now at scale s. This sum is bounded by the product over vertices of (1+∑_{e incident} λ_e)^(1/2). Indeed use a tensor at each vertex with entries one at the empty selection, √λ_e for a single incident edge and zero otherwise. Equality of the bits on each edge gives the sum. Contract all common indices at each step and use Cauchy–Schwarz, as for the Frobenius norms in the previous work.

If there are N_s ordinary s-blocks then ∑θ_e≤N_s/2 by disjointness of channel actors. Taking logarithms and using the tangent inequality for log at 1+α_s shows a loss from (N_s/2) log(1+α_s) of at least

    ((N_s/2−∑θ_e)W_s + ∑Δ_e) / Z_(2s).

Call an actor assigned if it moves in some channel to another ordinary s-block, otherwise free. For s=1 there are no such edges. Allocate a saving to each actor individually. Since W_s≥s q^p_s, and Δ_e≥θ_e q^E_s, we have at least

    q^p_s/(2 Z_(2s)) per free actor,
    μ q^E_s/(2s Z_(2s)) per assigned actor, with μ for that channel.

For ordinary singletons use the full saving (log z)/2 per actor instead. The ordinary allotment before savings is (1/2)log Z_(2s) per block including its prefix factor. Each linked block is allotted log Z_(2s), with a saving q^c_(2s)/(2Z_(2s)) by log(1−u)≤−u. For s=2 the linked saving improves by the factor 2z. The allotments sum to at most log Z_n, since Z_(2s)≥Z_s². Each block of either kind therefore has a total saving at least G=q^E/(2Z_(2s)) where E=E_s in the ordinary case and E=c_(2s) for a linked block.

Drop all disjointness requirements for the remaining connected suffix ideals, including disjointness from those already counted. Their contribution to the logarithm is at most the sum of their weights in (2), by log(1+u)≤u. We charge at most 49/50 of each saving.

## Extending a seed

Order the types as ordinary 1, ordinary 2, linked 2, ordinary 4, linked 4, etc. Only types at or after a given earliest type may be used. Use a factor u=q^c_s/z on an ordinary nonsingleton block and u=q^d_s τ^(2s) on a linked one, bounding its prefix ratio. For now exclude singletons. Put K=u R^m where m is the block size. These factors decrease along the type order, and every K is at most K_2=q² R²/z≤4/15.

For any given nonempty suffix ideal J₀, the sum of (2) over connected extensions of J₀, using only the permitted blocks, is at most

    q^(cost J₀) product of K over blocks touched by J₀.                    (6)

Here is a decision tree proving (6). Start with all blocks touched by J₀ reached and all their men live. Pay q per participation for events already selected, and pay u for each reached block. Reserve a further factor R per live man. At each step take the chronologically first undecided event meeting a reached block. If omitted, mark it and all its descendants absent. If selected, take its entire still undecided past with it and reach all blocks involved, making their men live. Absences are inherited by all subsequent choices. As soon as a reached man has an absent event and no undecided events before his first absence, remove him from the live list. One can leave him on the list until that time. This rule never removes a man who can take part in an undecided exchange. If no event is eligible, connectivity leaves at most one completion.

Let r≥1 be the number of already reached men at the decision event. Its still undecided strict past involves only unreached blocks. An omission removes all r men, since no earlier event on any of their lines is undecided. The charge for this branch relative to the live factors is at most R^(−r). For selection it is at most q^r for r≥2, and at most q² K_2 when r=1 because another block must then be reached. We have R^(−r)+q^r≤1 for r≥2, and R^(−1)+q² K_2≤1 as K_2≤1/2. This proves the estimate by induction on the number of undecided events.

## Nonsingleton charges

For an ordinary earliest type s≥2 write K for its block factor and K' for the next one. All actor assignments below refer to actors who move in the suffix ideal being charged.

* If some earliest block uses a free actor, charge a definite such actor. Fixing the actor forces his first suffix event and its inclusive past. This downset cannot stay in two ordinary s-blocks, since otherwise he would be assigned. If it touches a larger type its weight in (6) is bounded by q² K K'. Otherwise at least three blocks have been reached, at cost at least three, giving q³ K³.
* Otherwise each earliest block touched has some activated channel to another such block. The first event of every one of its participating men is in his channel. Consider the graph of activated channels. If a vertex meets two, charge a definite such vertex. If it has a assigned actors in total then at most binomial(a,2) pairs of minimal channel events need to be considered. Each chosen pair is minimal in the suffix, touches three blocks and has cost at least four. Thus this charge is at most binomial(a,2) q^4 K³.
* In the remaining case these channels are disjoint. Choose an activated pair and divide the charge between its blocks. Connectivity and exclusion of isolated equal pairs force a selected event meeting that pair and an outside block. Choose a minimal channel event and the first such external event in the suffix's fixed linear order among those selected. The latter is the first external event on one of its actors in the pair, giving at most 2s possibilities. Take the union of the two inclusive pasts. If a later type is met its bound in (6) is q^4 K² K'. Otherwise an outside actor's own first event in its activated channel to a fourth block must also be included, since the activated graph is a matching. The bound is then q^6 K^4. At a block with a assigned actors this gives at most a s max(q^4 K² K',q^6 K^4) after sharing.
* For a linked earliest type of size 2s, charge any such block. Each of its 2s actors has a fixed first suffix event if it participates. By (6) the total charge is at most 2s q² K², writing K for the linked factor. Each such event’s past reaches at least two blocks. In fact share equally among all touched blocks of this earliest type. For s=2 this halves the estimate. If there is only one such block touched, each receiving actor's first past reaches a later type whose K is at most half the linked factor, and otherwise the divisor is at least two. For each actor the same fixed past bound applies to both alternatives.

Compare the free-actor charge with q^p_s/(2 Z_(2s)), and the sum of the two assigned charges with a μ q^E_s/(2s Z_(2s)) using a≤s. If the s=4 vertex has an adjacent pair of channels, all its channels are partial with μ=2. For s=4 without adjacency put the first assigned term equal to zero and use μ=1. For a linked block use q^c_(2s)/(2Z_(2s)), improved by 2z at s=2. Writing Y=Z_(2s), K=q^c_s R^s/z, K'=q^d_s τ^(2s) R^(2s), the resulting ratios are bounded by

    free          2Y max(q^(s²) τ^(2s) R^(3s)/z, q^(c_s+1) R^(3s)/z³),
    assigned      Y/μ times the sum of
                    s(s−1) R^(3s) q^((s²+2)/3)/z³
                    and 2s² R^(4s) max(τ^(2s) q^((4s²+2)/3)/z², q^(s²+2)/z^4),
    linked        4s Y R^(4s) τ^(4s) q^((2s²+4)/3), divided by 4z at s=2.

Use Y=Z_4=z²+W_2 at s=2 and Y≤R^(2s) otherwise. Each term is nondecreasing in q, since for q≤1/2 even q²/z^5 is nondecreasing. Direct substitution at q=1/2 gives ratios below 0.93 at s=2,4 and below 0.01 at s=8. For s≥8 each term decreases on doubling since the polynomial factors grow by at most five, the geometric factors by at most R^(6s)τ^(4s), and q powers gain at least s². This proves the nonsingleton charges are within 49/50 of the savings.

## Singletons

For a connected choice meeting singletons, share its weight among the touched singletons in proportion to multiplicities. Give multiplicity one to a singleton whose first event is minimal in the suffix (a root), and two to each other singleton. If the sum of multiplicities is w, use 1/w=∫₀¹ t^(w−1) dt. For a fixed receiving singleton of multiplicity a this amounts to charging t or t² for each reached singleton and multiplying by a/t. We bound the integral by a right sum on a rational mesh, as all charges after the multiplication are nondecreasing in t.

For a fixed mesh point 0<t≤1 use factors D,V to be specified, where 7/6≤D≤V≤2. In the proof of (6) reserve D for a live man who already has a selected event and V for one who does not. For a reached nonsingleton block with m actors use the bound u V^m≤k=V²/5. Indeed q²/z≤1/5, and further types only decrease even with V=2. A newly reached singleton has a selected event, so its factor including the t weight is tD for a root and t²D otherwise. Put u₀=tD. We require

    1/D + max(t u₀, u₀/2, k)/4 ≤ 1,       1 + D max(u₀,k)/4 ≤ V.           (7)

The induction still works. For r≥2 the omission factor is at most D^(−r), and selection at most q^r because q u₀≤1 and every new singleton costs a participation. For r=1 a new block at the event is mandatory. If the one reached man has no selected event, selection has factor at most (D/V) q² max(u₀,k), since his own live factor changes. Omission costs at most 1/V. If he has a selected event, the decision event is not minimal, as his selected event precedes it. A new root there must have an earlier first event in the required past. Its extra participation pays an extra q≤1/2. Thus selection costs at most q² max(t u₀,u₀/2,k) and omission at most 1/D. In all cases unused factors for additional new singletons are paid by their own participations. In particular the extra participation of a root is distinct from all participations used to pay for any other new singletons. This proves (6) with the stated live factors and weights.

For each receiving singleton take as seed the inclusive past of its first event. If it is a root and only singletons occur, the first event has at least three actors. A minimal swap of two singletons would have been merged. The charge at this mesh point, divided by q², is at most u₀²D/2. If a later type occurs the bound is Dk. For a nonroot, the seed contains at least two events, and if their total cost is c they have at most c−1 distinct actors by comparability along a path. When only singletons occur, a minimal event involves at least three of them besides the receiver, so c≥5. Bound by 2t D q³ u₀³ max(1,u₀)^(c−5) q^(c−5)≤t D u₀³/4. When a later type occurs, c≥4, and besides the receiver and at least one man of a larger type there are at most c−3 singletons. The bound is t D k max(1,u₀)/2. Each of these four alternatives is determined before integration by the fixed seed.

For j=1,...,48 put v=j/48, t_j=2v/(1+v²), t=t_j, D=max(7/6,1+v²), V=max(D,1+t D²/4). Check (7) at each j. With t_0=0, direct rational summation gives, componentwise,

    ∑ (t_j−t_(j−1)) (u₀² D/2, Dk, t D u₀³/4, t D k max(1,u₀)/2)
      < (0.421, 0.400, 0.218, 0.144).

This is at most 49/50 of the available per-singleton saving in units of q², since (log z)/2≥7q²/16. This completes the estimates.

## Finishing the induction

For a nonhierarchical history the logarithmic deficit from log Z_n is at least ∑G/50 unless the one-block case applied. Because counts are at least one, this is a lower bound on the absolute deficit as well. At n≥8 the exponent E of any remaining block is at most c_n−n, even for ordinary s=n/2 since c_(2s)−E_s=s²−2. Thus even one saving G/50 covers q^c_n/2, using R^(2s)≤(4/3)^(n/2) and 3^(n/2)≥50 at n≥8. At n=4 the same holds in the presence of a singleton since c_4−2=8. For just two ordinary blocks of size two use the two-block estimate directly if θ=1. Otherwise W_2≥2q^p_2 and the unused fraction suffices. The cases n=1,2 are immediate. This proves (1).
## Reverse ranks

For a complete strict profile on n couples put M=n(n−1). A term of ordinary men's rank r has reverse cost M−r. This cost dominates the number of participations still to come on the visited lists, since every later partner is strictly worse. Map a stable matching to the complementary ideal in the reversed history. The proof at t=1/q gives the claimed result for q≥2 upon multiplying by q^M. For the canonical history the polynomial is reciprocal, since reversal preserves the family. Equality at either end requires hierarchy. If the history is nonhierarchical the actual profile gap for q≥2 is at least q^(M−c_n)/2. The first-difference result at high degrees follows in the same way.
