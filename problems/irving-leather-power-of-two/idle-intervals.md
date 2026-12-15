# A participation bound allowing idle participants

Use the same interval conditions as [the synchronous argument](intervals.md), but permit any number of men to sit out each layer. Singletons in a layer's partition represent idle participants and are not events. Empty layers may be suppressed. In the definition of no return, a partnership can persist through consecutive matchings. Every event is a cycle of length at least two. Assume on every interval that a man reaches his entire component on tracing back and that component sizes are powers of two. In the swap case the latter follows by the same doubling argument, with idle vertices treated as singleton cycles for propagation.

**Theorem.** For every x≥1 and N=2^k participants on each shore, if the total cost of a history P is w, its antichain polynomial satisfies

    F(P) ≤ b_k (1+w/N)/N.                                                (A)

In particular its ideal count is at most a_k (N+w)/N². At w=N(N−1) this is sharp. Every equality in the bound F(P)≤b_k requires w=N(N−1).

Here (b_0=1,b_1=1+x,b_{k+2}=3b_{k+1}²−2b_k^4). For any interval I put l(I)=1+w(I)/N. This quantity is the average number of distinct partners per man, so l(I)≤N. Write d_1=x and d_k=(b_(k−1)²−b_(k−2)^4)/2^(k−2) for k≥2, as in [the interval proof](intervals.md).

**Second induction assertion.** For an expanding prefix K of I, meaning that every component grows upon adjoining the next layer, we have

    F(I)−F(K) ≤ d_k (l(I)−l(K))                                         (B)

when k≥1. We use this also for expanding suffixes by reversal.

## Decomposition

At k≥2 call a window short if disconnected or if of length at most two matchings. The formula (1) of the synchronous argument is unchanged. In particular it holds with any short maximal window chosen as starting window. The cost added on either side is exactly the cost of the adjoining short window minus the cost of its overlap. The overlaps either expand in each of the two directions used for adding windows or consist of a single matching. Hence in (B) also admit any prefix K without events, even if the next layer has idle men.

For clarity, if extending an old window by one layer makes it connected, and the old window is disconnected, each orbit of that layer meets every old component by full reach, including orbits through previously idle men. Thus no singleton orbit is possible there. If the old short window is a connected pair, its last layer is a full cycle. Its overlap with the next window consists of a single matching, so expansion towards that next window might fail if its next layer has idle men. In this case the overlap is still admissible because it has no events. We may suppress idle layers within any restriction.

## Induction

At k=0 there is no event. At k=1 there is at most one swap, giving (A) for x≥1 and (B). Fix k≥2, and put

    m=N/2,    B=b_(k−1),    ρ=b_(k−2)²/B,    D=m d_(k−1)/B=2(1−ρ).

Then 0<ρ≤1/2 by the recurrence and x≥1. Also b_k/B²=3−2ρ² and m d_k/B²=2(1−ρ²)=D(1+ρ).

Consider a disconnected window J with an admissible proper prefix K. As before group its components into two halves. Let f,g be the two values F of those halves divided by B, and p,q the corresponding normalized values on K. Use α=l(J)/m and δ=(l(J)−l(K))/m. By (A) on each half,

    f+g≤2α,    F(J)/B²=fg≤α²,    α≤1.

Each half over K is disconnected because every component grows within its half in the next layer, or because the prefix is empty of events. Group each into quarters. Thus 0≤p≤min(f,ρ), 0≤q≤min(g,ρ). By (B) in the halves,

    f−p+g−q ≤ 2D δ.

It follows that

    (F(J)−F(K))/B² ≤ D (ρ+max(ρ,α)) δ.                                  (C)

In fact if g≤ρ use fg−pq=(f−p)g+p(g−q), and likewise if f≤ρ. Otherwise

    fg−pq = ρ(f−p+g−q)+(f−ρ)(g−ρ)−(ρ−p)(ρ−q).

The last two terms combined are at most (f+g−2ρ)²/4, which is at most (α−ρ)(f−p+g−q)/2. This proves (C).

A connected pair J, necessarily a single N-cycle, has α=2/m≤1 except at trivial orders, and δ=1/m. Its contribution x must satisfy (C) at any aggregate maximum a≥α. It suffices to show

    m²(1+x)≤4B²,     m x ≤ 2Dρ B².

The first follows from B≥(1+x)^(m/2) and m²≤4·2^(m−1), and gives F(J)/B²≤α². The second follows from D≥1, ρB²≥B and B≥(1+x)^(m/2)≥(m/2)x. These facts include m=2. If the whole history is empty of events, (A) is immediate from b_k≥N.

Now (C) is no larger than (B), by α≤1. For (B) on a general interval, an expanding prefix is disconnected. It lies within the first maximal short window. A prefix empty of events does also. Apply (C) from the prefix to the end of this first window if needed, and then to each following window on its overlap. The l-increments telescope and give (B).

For (A) put β=l(I)/m≤2. Start (1) with a maximal short window of largest α, denoted by a. Applying (C) in both directions gives

    F(I)/B² ≤ a² + D (ρ+max(ρ,a))(β−a) ≤ (3−2ρ²) β/2.                   (D)

Here 0<a≤1 and a≤β≤2. To check the second comparison use affinity in β. At β=a use a≤1. At β=2 and ρ≤a≤1, the derivative of a²+D(ρ+a)(2−a) in a is 2(1−D)a+D(2−ρ), at least 2−Dρ>0, and the value at a=1 is 3−2ρ². On [0,ρ] the expression a²+2Dρ(2−a) is convex, and at a=0 it is 4Dρ=8ρ(1−ρ)≤2. This proves (D) and completes the induction.

## Equality

For x≥1, equality in F≤b_k characterizes the hierarchical histories up to commutation. The cases k=0,1 are direct. Equality in (D) forces β=2 and a=1. Every increment away from the maximizing window has strictly positive cost after deleting empty layers, and (C) gives strictly less than the slope in (D) unless the new window also has α=1. A connected pair cannot give equality as an anchor or in (C): the second elementary estimate there is strict because B>(m/2)x, and the first is strict for powers of two m≥2. Hence all maximal short windows have two full halves. The anchor has both halves maximizing their bound. At each extension f,g≤1 and p,q≤ρ; equality in (C) at α=1 needs f=g=1 and p=q=ρ, by the proof of that inequality. Indeed the case of one of f,g at most ρ gives a smaller slope. Otherwise f+g must be 2 and then f+g−p−q=2−2ρ. Each restricted overlap therefore consists of two maximizing quarter histories. Now every window has l=m and every overlap has l=m/2. Counting the costs gives precisely three windows.

By induction the histories on each half are hierarchical. Their first and last child trees are determined by the shared events, read by each man's local rank. More explicitly the overlap is an initial or terminal segment of a hierarchical half-history, and has exactly two quarter components there. A terminal segment that includes a central swap would have a connected component on the entire half. That swap connects both child histories, and its future reaches every actor of both children by saturation in them. Thus the terminal segment lies inside the final child histories and fills them by the cost equality. Reverse for an initial segment. This argument works after commuting disjoint events because the segment is an upset or a downset in the respective order.

The two overlaps are therefore the two sets of child histories of the middle window. The events between them are its central swaps, one on each man. The initial window uses up every partnership on each of its halves. The remaining partners of each man must come from the other half, so the final halves coincide with the initial ones and the middle swaps go between them. The same four child actor sets, with the same subtrees from the overlaps, are used in the two outer windows. The middle swaps pair entire children by tree isomorphisms, as they are the central swaps of two hierarchical half-histories. This proves the characterization. Attainment follows from the synchronous construction.

## Scope

The proof uses no order-of-movement bound except no return, even inside a disconnected piece. It works because each disconnected window has two halves and the overlaps are empty of events or expanding within those halves. A connected pair is handled separately. The condition on all intervals, including very short ones, is substantive. A word of just two swaps sharing one man cannot meet it, even after inserting idle layers. The synchronous proof supplies coefficientwise control there under its own all-men-move hypothesis. The present argument gives the scalar bound for all x≥1.
