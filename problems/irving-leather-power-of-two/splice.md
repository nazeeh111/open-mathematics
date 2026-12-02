# A restricted extremal theorem for four canonical blocks

**Claim.** Write m = 2^h. Use four canonical m-by-m XOR schedules as the quadrants of a complete profile of side 2m. Allow independent labels inside the quadrants and an arbitrary pairing of the men at the central transition, as specified below. Every such profile has at most a_(h+1) stable matchings, and the aligned XOR profile attains equality. This rules out excess witnesses in this class at all scales. Whether every extremizer can be bounded by this class remains open.

## Profiles and their counts

A schedule on n men and n women consists of n bijections P_t (0 ≤ t < n), such that each man visits each woman exactly once. A man prefers earlier partners and a woman prefers later partners. These are complete strict rankings. In the canonical schedule with binary labels, P_t(i) = i XOR t. From t to t+1 the men exchange partners in disjoint pairs with difference t XOR (t+1).

For any schedule with paired exchanges, stable matchings are in bijection with sequences of sets E_t of men, one for each transition t to t+1. Each E_t is a union of exchange pairs of that transition, and E_t contains E_(t+1). To see this, assign each participant the round of their matched edge. Under P_t, a man matched later than t must meet a woman matched later than t. Equality of the numbers of such men and women makes this implication an equivalence. Under P_(t+1), the same equivalence follows by adding the matched edges of round t+1 to the equivalence for rounds strictly later than t+1. Therefore the sets of men matched later than t are invariant under the paired exchanges. Conversely, start at P_0 and execute the selected pairs in round order. Immediately before transition t, each man still eligible to exchange has partner P_t(i), by nesting. Hence executing the pairs preserves a bijection, and each man's last position is his assigned round. The women carried past round t are exactly P_t(E_t), since subsequent exchanges only use men carried past t. These women end at rounds later than t. This excludes a blocking edge in every round and recovers E_t from the matching. The same account works for the empty sequence when n=1.

First use two independent canonical schedules on the diagonal quadrants for m rounds. At the middle transition every man exchanges partners with his designated partner in the other group. Then run the two off-diagonal canonical schedules for m rounds starting at the resulting matching. Within each quadrant allow arbitrary relabeling of men and women consistent with these endpoints. Thus the four copies can put different orders on the common set of m middle pairs. The canonical schedule of side 2m has this form. Its two halves have the same hierarchy of dyadic blocks, indexed by the low h bits of the men, since the middle partner exchange sends i to i XOR (2m-1), which preserves that hierarchy up to relabeling.

## Boundary counts

Let f_h(S) count the nested choices in a canonical block for which every selected exchange uses only men in S. Put A_h = f_h(full). Reversing the transition list gives the same exchange pairs in reverse order, since complementing all h bits preserves the XOR difference. Thus the same function counts the choices of omitted exchanges at the end by reversing the order.

For a specified set S of selected middle pairs the four choices are independent. In each early block, men indexed by S must have completed every earlier exchange. Omitted exchanges form a nested sequence in reverse order supported on the complement. In each late block the selected exchanges must be supported on S. With independent relabelings the total is therefore a sum over S of four factors, two permuted copies of f_h(S) and two permuted copies of f_h(complement S). Pair an early factor with a late one and apply Cauchy–Schwarz to the two products. Relabel the summation variable separately in each squared norm. The resulting upper bound is the maximum over permutations p of

    Z(p) = sum_S f_h(S)^2 f_h(p(complement S))^2.

Aligned halves give Z(identity).

For the canonical dyadic halves L and R, whenever S is proper,

    f_h(S) = f_(h-1)(S intersect L) f_(h-1)(S intersect R),

using the low-bit labels in each half. Here is the dependency argument. Trace the predecessors of one man immediately after all transitions in a block, including both men whenever tracing backward through a swap. The resulting set contains all men in the block. Induct on h. Both halves have this property at the end of the early segment. In the late segment a backward path can always retain its man. Crossing the middle adds his mate in the other half and tracing the early segment reaches both full halves. In particular, selecting even one middle exchange needs all men as support (for singleton halves its own endpoints supply the support). Later exchanges require a middle exchange by nesting. A proper S therefore permits only early exchanges. Conversely every two legal early choices can stop before the middle.

All early-only choices give A_h ≥ A_(h-1)^2. Since f_0 is identically one, the preceding recursion gives the multiplicative formula

    f_h(S)^2 = product over nonsingleton dyadic nodes D
               of (1 + c_D 1[D is contained in S]),
    c_D = (A_j / A_(j-1)^2)^2 - 1 ≥ 0,   |D| = 2^j.

Indeed, multiply the two child formulas and correct the full-set value by its ratio. This proves the formula without assuming the desired recurrence.

## Aligning two dyadic hierarchies

View S and its complement as red and blue. In Z(p) the red rewards use one dyadic tree and the blue rewards another, with leaves paired by p. More generally each leaf can be red, blue, or neutral, with respective nonnegative weights r,b,q constant across leaves. The weight of a coloring is the product of its leaf weights and the factors above for each entirely red node in the red tree and entirely blue node in the blue tree. Initially (r,b,q) = (1,1,0).

Expand all node factors in both trees. A term requests a set of bottom sibling pairs X in the red tree and Y in the blue tree, obtained as unions of leaves of requested nodes. Its coefficient is nonnegative and independent of p. Its coloring weight is zero when the requested leaf sets intersect. Otherwise, if X and Y denote sets of pairs, its weight is

    r^(2|X|) b^(2|Y|) (r+b+q)^(m-2|X|-2|Y|).

Terms with more than m requested leaves cannot be disjoint and can be discarded. The nonzero weight depends only on the sizes. Draw an edge per wired leaf between its red and blue sibling pairs. The resulting bipartite multigraph is 2-regular. Its cycles, including doubled edges, decompose by alternating colors into two perfect matchings u and v. Disjointness requires both u(X) and v(X) to avoid Y. Rewire the leaves so each pair on the red side joins its whole mate under u. Every previously feasible term remains feasible with the same weight. Other terms have nonnegative weight. This proves domination term by term by a wiring that respects bottom pairs.

In that wiring collapse each common bottom pair to one leaf. It is red if both children are red, blue if both are blue, and neutral otherwise. Its new weights are

    r' = r²(1+c_red),    b' = b²(1+c_blue),
    q' = (r+b+q)² - r² - b².

The factors for higher nodes are precisely their old factors on the collapsed leaves. The new weights are constant across leaves since rewards depend only on level. Repeating the argument straightens the wiring at every level and only increases its sum. A straightened wiring identifies the two dyadic hierarchies, giving the same value as the identity. This proves Z(p) ≤ Z(identity), including the singleton base case.

## Identifying the value

Let A_0=1 and A_1=2 from the one- and two-person schedules. The middle-set formula gives A_(h+1) = Z(identity). For h≥1 replace each f_h by the product of its two child functions. The resulting sum factors over the halves and equals A_h². Only S empty and S full need a correction. Each contributes A_h² in place of A_(h-1)^4, since f_h(empty)=1. Hence

    A_(h+1) = 3 A_h² − 2 A_(h-1)^4.

This is the stated Irving–Leather sequence. The argument requires canonical subblocks and a paired middle transition. A general strict profile need not even admit a common schedule of rounds.

[Finite boundary-count replay](splice.py) · [Direct eight-person profile search](schedules/README.md) · [Irving and Leather's counting paper](https://doi.org/10.1137/0215048)
