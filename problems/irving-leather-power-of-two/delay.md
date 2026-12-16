# Charging the delay of a stable partnership

**Scope.** Fix a chronological history on n couples, starting at the identity by relabeling. The steps are arbitrary single cyclic exchanges of length at least two. No one meets a partner a second time after leaving that partner. Order events by transitive closure of chronology on each man's line. Equivalently use all men and women since successive events of a woman share the man she was paired with between them. The ideals in this order are counted by J. A subset closed under predecessors can be performed first by commuting disjoint events, preserving the lists and the orders. Any complete strict preference profile has at most J stable matchings for some such history by the rotation theorem and relaxation, or by the direct label argument in the rank paper. Use the degree potential and branch criterion of [Ghorbani and Mnich, §§4–6](https://arxiv.org/html/2611.06494v1), with a new estimate for its support sum and modified inequalities. We give the details below for self-contained checking.

## A meeting-time inequality

Give each initial man and woman the common label of their starting pair. For an event e let S(e) be the set of labels participating in its past including e, and s(e)=|S(e)|. The male and female label sets in any downset agree. The initial matching leaves an initial pair together until both participate. A person v is a man or a woman. Write d_v for the number of events on that person's line, and S_v(i) for S of the ith event on it. Put S_v(0)={the initial label of v}. These sets are nested. They contain the labels of all partners met up to the corresponding event, so |S_v(i)|≥i+1.

Consider a new partnership after e, between man m and woman w, whose ranks in events on their lines are r,t (i.e. they have had r,t changes, including e). Denote their labels by a,b, respectively. They differ by no return. Let

    u = min {i : b in S_m(i)},   v = min {j : a in S_w(j)}.

Then 1≤u≤r and 1≤v≤t. The key inequality is

    u+v ≤ s(e).                                                        (1)

Indeed take the union of the downset through m's (u−1)st event and that through w's (v−1)st event, with empty downset at rank zero. The first downset has no label b and the second has no label a. No event of their union has both a and b in its past. Run the union first. The u women met by m through the indicated position and the v men met by w through her position are now two sets that cannot be paired across. To see this, any current partnership between these sets would have both labels in its past. The woman's line has already met m and the man's line has met w. If this current partnership is still initial, neither person has moved, so they could only be w and m themselves with the same initial label, impossible. Otherwise both encounters are in the past of its formation, including that event. All the people concerned and their current partners have labels in S(e), because the union lies within the past of e. The u women and the current partners of the v men are therefore disjoint subsets of s(e) women. This proves (1).

Let h_i be a nonincreasing sequence of positive weights and W(d)=∑_{i=1}^d h_i. The support excess at rank i of v is |S_v(i)|−i−1. It counts exactly the opposite-sex labels in S_v(i) not yet met by v. For an actual new partner at rank r with entry index u, his or her label contributes one unit of excess at every i=u,...,r−1. These units are distinct across partners, even when the rank intervals overlap. This is the delay counted in the title.

## A general support bonus

For example reserve the following early amounts for each person. At rank one keep min(s−2,2)h_1, and at rank two keep min(s−3,1)h_2. No reserve is drawn from later ranks. Write

    a_i=max(4,i+1),
    P_i(s,u)=h_i max(0,s−a_i)                         if i≤2,
    P_i(s,u)=(h_i−g_i)(s−i−1)+ ∑_{j=u}^{i−1}g_j     if i≥3,

where 0≤g_i≤h_i and g_1=g_2=0. (The sum is zero when u=i.) Across all people of both sexes the unreserved part of the weighted support excess dominates the sum of P over all incidences of participants with events at which they acquire a new partner. For i≥3 use h_i−g_i directly and use the rest via the delay interpretation. At lower ranks only the direct part is used after the reserve.

Suppose b_1=b_2=0, b_i≥0 and for every r,t≥1 and 1≤u≤r,1≤v≤t,

    P_r(s,u)+P_t(s,v) ≥ b_r+b_t,    s=max(r+1,t+1,u+v).                 (2)

Since P is nondecreasing in s and each pair has equal support size on its two incidences, (1) implies that the total weighted support sum dominates the sum of the early reserves and the quantities

    H_d=∑_{i=1}^d ((i+1)h_i+b_i)                                        (3)

over all people (for both sexes together).

One family of choices is g_i=h_i/2 for i≥3 and, for i≥3,

    b_i=min( (W(i−1)−W(2))/4,
             min_{1≤j≤i} ((2j−i−1)h_i+W(i−1)−W(j−1))/2 ).              (4)

These are nonnegative since W(i−1)−W(j−1)≥(i−j)h_i. To verify (2), assume r≥t. If t≤2 and r≥4, the (r−3)h_t from the smaller rank suffices. If r≤3 both bonuses vanish. For r,t≥3 with min(u,v)≤2, put G_i=W(i−1)−W(2). If u≤2 the combined delay contribution is at least G_r/2, which suffices. If v≤2 add (r−t)h_t/2 from the direct part to G_t/2, giving the same bound. For u,v≥3, twice the left side of (2) is at least

    (h_r+h_t)(u+v)−W(u−1)−W(v−1)
        + W(r−1)+W(t−1)−(r+1)h_r−(t+1)h_t.

The first line is at least Q(2h_r)+Q(2h_t) with Q(z)=min_{j≥1}(jz−W(j−1)), by concavity of Q, and Q(2h_i) is attained at j≤i. This proves (2). For this argument assume ∑h_i finite.

## Conditions for branching

Write L(z)=−log(1−exp(−z)), decreasing and convex on positive z. Put σ_d=H_d−L(2h_d) and

    A_1=4h_1,        A_c=H_c+h_1+h_2 for c≥2.
    T_2=h_1+h_2,     T_a=h_(a−1)+2h_a for a≥3.

Assume

    2h_1 ≥ log 2,      h_1≥h_2,
    σ_d ≥ −h_2 for d≥2,                                                   (5)
    L(T_a+h_c)−A_c ≤ σ_a−h_1 1[a=2]                for all a≥2, c≥1.      (6)

In addition to monotonicity and (2), these suffice for the upper bound

    log J ≤ F = (1/2) ∑_v W(d_v),                                         (7)

with both sexes counted. In particular J≤exp(n∑h_i). For comparison, the right side in the first-label inequality of Ghorbani and Mnich uses no support bonus b_i. Our early reserves and (6) bypass the later special cases in their proof.

For an event e, define p(e),q(e) as the decreases in F when deleting the whole past or whole future of e, each including e. Histories left by either deletion are legal. Commute the downset to the beginning or the upset to the end, then remove it. Degrees are reduced by the numbers of removed occurrences. The number J is the sum of the two smaller counts by whether e belongs to the ideal. It suffices to find e with L(p(e))≤q(e), equivalent to the two exponential bounds summing to at most exp F. This gives induction on the number of events. The empty case is immediate.

Call a starting label active if it occurs in any event. Both people at an active label i have the same first event e_i. We shall show

    ∑_{i active} L(p(e_i)) ≤ ∑_{i active} q(e_i).                         (8)

Indeed the second sum is (1/2)∑_{v,r} |S_v(r)| h_r, since a deletion starting at e_i removes the rth event on v's chain and everything later on that chain exactly when i is in S_v(r). So by (3) it covers (1/2) the sum of H_{d_v} and the early reserves for both sexes. We need only averages of these budgets. When convenient compute the downset losses p_m,p_w using just the W(d) sum for the men or just for the women, omitting the factor 1/2. Convexity gives L(p)≤(L(p_m)+L(p_w))/2. We suppress the sex index when using either of the one-sex losses and degrees.

## Accounting at first events

A group consists of all labels sharing a first event. A first event of support size two is a swap on two new labels, called an initial swap. If the group has one label x and support size three, the event must be a swap of x with one participant u of an initial swap on u,v. Indeed before x joins, the only earlier possible move in the past is a single swap on u,v, and a three-cycle then returns one of the pair to an old partner. Such a singleton group of support three is called exceptional. The earlier actor u is called its parent on the men's side. The woman labeled v is the parent on the women's side. This is each parent's second event. There is at most one such child per parent on each side. A group of two new labels cannot have support three, as only one label could have moved previously.

At a group with k new labels, the downset decrease on one sex is at least the sum of their h_d. By convexity, the group's total cost is thus at most the sum of L(kh_d) over its new labels. For k≥3 we can use H_d+h_1 since L(2h_d)≤H_d+h_2 for d≥2, L(2h_1)≤H_1, and s≥3 at rank one. A group with k≤2 which is neither an initial swap nor exceptional has support at least four. At every such label use

    H_d + 2h_1 + h_2 1[d≥2].

This is available by the support monotonicity at ranks one and two. It suffices even for k=1 since L(h_d)−L(2h_d)≤log 2.

For an initial swap with a participant of degree at least two who has no associated exceptional label on the chosen side, the second support has size at least four. Otherwise work inside the past of that second event on three labels. A first move after an initial swap on three labels can only be an exceptional swap, and no further event inside the three is possible. The participant of the two swaps has exhausted all three partners. The two remaining people cannot swap because one would revisit a partner. This also proves that the second support of an exceptional participant, if present, has size at least four.

It remains to group each initial swap with all its exceptional labels. Its own two labels of degrees a,b have total cost at most L(2h_a)+L(2h_b). A label of degree d among the two has H_d, increased by h_2 when d≥2 and it is not a parent. An exceptional label x with parent of degree a (and other initial participant of degree b) has degree c and cost at most

    L(h_(a−1)+h_a+h_b+h_c),                                             (9)

since its past includes the initial swap and the new swap. Its available amount is H_c+h_1+h_2 1[c≥2]=A_c−h_1 1[c=1].

Let Φ(t)=sup_{c≥1}(L(t+h_c)−A_c) for t>0. This is convex and decreasing. By (6) we have Φ(T_a)≤σ_a−h_1 1[a=2]. We prove that the total cost of this group of labels for one sex minus its available amounts is at most

    h_1 ∑_{x exceptional in the group} (1[c_x=1]−1[a_x=2]).              (10)

With no exceptional label, this is immediate from (5). With one, set D_a=h_(a−1)+h_a. It suffices to have

    Φ(D_a+h_b)≤σ_a+σ_b+h_2 1[b≥2]−h_1 1[a=2].

For a=2 use g_2=T_2, monotonicity and (5). For a≥3, use (6) at max(a,b), since D_a+h_b≥T_max(a,b). The other σ is covered by the h_2 term unless b=1, in which case σ_b≥0. With two exceptional labels both a,b are at least two, and it suffices that

    Φ(D_a+h_b)+Φ(D_b+h_a)≤Φ(D_a+h_a)+Φ(D_b+h_b)
                           ≤σ_a+σ_b−h_1(1[a=2]+1[b=2]).

The first inequality follows by convexity since D_i and h_i are both nonincreasing and the sums of arguments agree. The second follows from (6) and monotonicity.

Finally the two sex versions of (10) cancel. After an exceptional swap, the new man is paired with the female parent on her second move, and the new woman with the male parent on his second. A current man and woman either move together at their next change or both stay to the end. Thus c_m=1 exactly when a_w=2, and conversely with sexes exchanged. This proves (8) and hence (7).

## A first unrestricted numerical consequence

Here is a particular infinite sequence giving J < 2.648^n for every n≥1. Use N=24 and divide the three columns h,g,b of [the certificate](delay-weights.txt) by 10^12. Its last separate integer divided by 10^12 is C. For i>N use

    h_i=C/(i(i−1)),    g_i=h_i/2,    b_i=(ρ i−1)h_i,     ρ=414/1000.

The [exact checker](delay-check.py) verifies the finite arithmetic. We give the reductions to those tests. All powers, sums and products in the checker use rational or integer arithmetic. Put p_i=h_i−g_i and G_j=∑_{i≤j}g_i.

### The bonus test (2)

For r,t≥3, it suffices to verify the following two families of inequalities for all i,j≥3.

    b_i ≤ (2j−i−1)p_i+G_(i−1)−G_(j−1),                                 (11)
    b_i+b_j ≤ G_(i−1)+(j−i)_+ p_i+(i−j)_+ p_j.                          (12)

Indeed for u,v≥3 use Q(z)=inf_{j≥3}(jz−G_(j−1)). Since Q is concave, 2Q(p_r+p_t)≥Q(2p_r)+Q(2p_t). Hence the combined direct and delayed payments are sufficient by (11), using s≥u+v. For u≤2 use (12) with i=r,j=t, since the delay on the first incidence contributes G_(r−1) and the direct terms at least the other two summands. Swap roles if v≤2. When either rank is ≤2 it suffices to have b_i≤(i−3)h_2 for i≥3. For i>N this follows from the value at N+1 and the decrease of b_i, immediate from its formula using ρ N>2.

Check (11) for 3≤i≤2N and 3≤j≤N+1. For i≤N and j>N the expression on the right is nondecreasing in j since 2p_i≥g_(N+1). For i,j>N the right side divided by h_i equals

    ( (2j−i−1) + i(i−1)/(j−1) − i )/2
        ≥ √(2i(i−1)) + 1/2 − i ≥ ρ i−1

by the arithmetic-geometric mean and √2>1+ρ. Finally for i>2N the right side is nonincreasing in j up to N+1 because 2p_i=h_i≤min_{3≤k≤N} g_k. This handles (11). For (12) check 3≤i,j≤N+1. When only one index exceeds N the right side is nondecreasing in that index, and when both exceed N use G_N≥2b_(N+1).

### Logarithmic tests (5) and (6)

For d≥N+1 the sequence σ_d is nondecreasing. Indeed

    H_(d+1)−H_d=C(1+ρ)/d,
    L(2h_(d+1))−L(2h_d)≤log((d+1)/(d−1))≤2d/(d²−1).

The first inequality follows from integrating 1/(exp(t)−1)≤1/t. For the second use log z≤(z−1/z)/2 at z≥1, by differentiating. The checker compares C(1+ρ) against 2d²/(d²−1) at d=N+1. Thus check (5) only to N+1.

For (6) put M=112. It suffices to check (6) for 2≤a<M and 1≤c≤min(N,a−1), together with

    L(T_2) ≤ σ_2+A_2−h_1,     2σ_(N+1)≥log 2−h_1−h_2,     σ_M≥h_1.

The first handles all c≥2 when a=2 by monotonicity. If c≥a≥3, then T_a+h_c≥2h_c and L(T_a+h_c)−A_c≤−h_1≤σ_a. When a,c>N use L(h_c)−L(2h_c)≤log 2 and the second auxiliary inequality. For a≥M and 2≤c≤N, similarly L(h_c)−A_c≤log 2−h_1≤h_1. At c=1, L(h_1)≤4h_1 follows from exp(−h_1)≤1/√2, since 1/√2+1/4<1. Thus the last auxiliary test suffices.

The checker bounds exp(y) below by its degree-64 Taylor polynomial at zero for y>0 evaluated by downward rounding every step in fixed point, with denominator 10^18. It uses L(x)≤z iff exp(−x)+exp(−z)≤1 and L(x)+L(y)≤z iff exp(−z)≤(1−exp(−x))(1−exp(−y)). It checks 0.693148>log 2 with the same method. The exact sum is

    ∑ h_i = ∑_{i≤24} h_i + C/24 = 3894660891137/4000000000000.

The degree-19 Taylor lower bound for exp of the negative of this sum exceeds 125/331. This proves the stated strict base via (7). None of the finite numerics is used to infer an infinite tail by sampling.
