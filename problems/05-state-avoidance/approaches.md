# Two approaches to the remaining case

## Tracking which states survive

Let Uₖ be the intersection of all images of Q under words of length at most k. If Uₖ is a nonempty proper subset and one such word realizes Uₖ, then Uₖ₊₁ is strictly smaller. Otherwise every letter would map Uₖ onto itself, by equal cardinality, contradicting strong connectivity.

The obstruction is visible in the family Aₙ of [Ferens, Szykuła and Vorel, §2](https://doi.org/10.4230/LIPIcs.MFCS.2021.46). Use their numbering and n ≥ 7. Their letter a omits just q₃, and b permutes the states. The hole travels along b from q₃ through q₄,…,qₙ to q₂, so all those states have disappeared from the intersection by depth n−1. Their Theorem 4 gives distance 2n−3 for q₁. Thus Uₙ₋₁ = … = U₂ₙ₋₄ = {q₁}, followed by an empty intersection. Even with the letter table fixed, the intersection alone cannot determine its successor. A general argument of this kind must retain joint information about the reachable images.

## Decreasing the mass of a reverse image

Fix a full-support probability distribution on letters. For the row-stochastic mean transition matrix, strong connectivity gives a positive stationary probability vector π. For any nonempty avoidable set S, some word of length at most n−1 gives a preimage of strictly smaller π-mass. Indeed, center its indicator column x by subtracting π(S) times the all-ones column. The spans of the columns M_w x over words of length at most k grow until they stabilize, and stabilization is permanent. The initial span has dimension one (S is proper). An avoiding word gives πM_w x < 0, so by depth n−1 some word has nonzero value. The mean value at that word length is zero by stationarity and independent letter choice. A negative value must occur at the same length.

This proves the proposed bound for a target of minimum stationary mass, and for one of the second distinct state mass when it is at most twice the minimum. In the latter case a first descent leaves either the empty set or a minimum-mass singleton; a second descent empties it. Intermediate proper sets are avoidable because a reset can be followed by a path outside each set.

Aₙ shows why two arbitrary descents do not suffice. Write p for the probability of b. The transition equations give π(q₁) = π(q₂)+π(q₃), π(q₃) = pπ(q₂), and π(q₄)=…=π(qₙ)=π(q₃). For the tail equalities, both letters advance q₄ through qₙ, so π(q₅)=…=π(qₙ)=π(q₄). The balance at q₄ is π(q₄)=pπ(q₃)+(1−p)π(qₙ). The exact preimage of q₁ under bba is {qₙ₋₁,qₙ}. It has mass 2pπ(q₂) < π(q₁). Every word avoiding that pair needs at least 2n−6 letters, since appending bba would otherwise beat the proven distance 2n−3 of q₁. For n ≥ 7 this exceeds n−1. The choice of the first descending word matters.

## Where the rank argument stops

The rank-three proof uses the full allowance of n−1 steps to reach a pair, whose remaining distance is bounded by n−1. A rank-four image can instead compress to a triple. The sum of the available triple and pair estimates allows the first compression to occur early without a contradiction. Thus the equality that forces the common exceptional state t in the proof has no counterpart from this counting argument for arbitrary minimum rank four. Counterexample searches in selected higher-rank families are recorded [with the generators and replay data](search/).
