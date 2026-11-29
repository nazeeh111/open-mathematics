# How short hints constrain robust information retrieval

Let B≥1 independent data bits be indexed by i, each with a fixed binary address σ(i) of width u≥1. Addresses may repeat. For every database, decoder i returns its bit using only the common hint and entries at Hamming distance at least (1−δ)u from its address. Assume 0<δ<1/2 and a worst-case hint length b≤δB bits. All maps are fixed independently of the data. Computation is unrestricted. This is the exact-decoding contract in [Mazor–Pass, Definition 7](https://eccc.weizmann.ac.il/report/2026/347/download/).

**Claim.** As δ tends to zero, every such scheme has

$$u=\Omega\bigl(\delta^{-2}\log(1/\delta)\bigr),\qquad
\log B=\Omega\bigl(\delta^{-1}\log(1/\delta)\bigr).$$

The first order matches the cited subset construction. For the second bound its upper bound on log B is larger by a factor of order 1/δ. All estimates are asymptotic with absolute constants.

### 1. A set of mutually unreadable entries

If S is a set of positions whose addresses have pairwise distances strictly below (1−δ)u, fix entries outside S to zero. Every decoder in S now gets the same readable data on every one of the 2^|S| restricted databases. Equal hints would force the outputs, and hence the databases, to agree. Therefore b≥|S|. Even if distinct lengths are visible, there are only 2^(b+1)−1 strings of length at most integer b, fewer than 2^|S| when b<|S|. This is the independent-set lower bound in index coding. Applying it to the most frequent address gives b≥B/2^u, so u≥log₂(1/δ). [Bar-Yossef, Birk, Jayram and Kol](https://webee.technion.ac.il/people/zivby/papers/indexing/indexing.full.pdf)

A direct finite version uses the radius R equal to the largest integer with 2R<(1−δ)u. Averaging over all binary centers puts at least B·2^(−u) times the volume of a radius-R ball inside one ball, counting multiplicities. Its diameter is at most 2R. The strict inequality matters since the decoder may read at equality.

### 2. A width bound from products of caps

Partition the u coordinates into m blocks as evenly as possible, 1≤m≤u. Choose a uniformly random center. For a fixed address, in a block of length h let X be the sum of h independent signs, +1 for matches to the center. Its second moment is h. Its fourth moment is h+6·binom(h,2)≤3h². Cauchy–Schwarz applied to X² on the event X²>h/2 shows

$$h\le h/2+\sqrt{3h^2\Pr[X^2>h/2]}.$$

Symmetry gives probability at least 1/24 that X>√(h/2). Keep addresses satisfying this strict test in every block. Independence across blocks and averaging over centers produce a center retaining at least B·24^(−m) entries, with arbitrary address multiplicities. In a block any retained point has distance less than (h−√(h/2))/2 from its center. Two retained points therefore have full distance less than u−Σ√(h/2). Each block has h≥u/(2m), so the sum is at least √(mu)/2.

If δ≤√(m/u)/2, the retained positions are mutually unreadable. Part 1 gives δ≥b/B≥24^(−m). Choose m=floor(log base 24 of (1/δ) divided by two). For sufficiently small δ, 1≤m≤u by Part 1 and 24^(−m)≥√δ>δ. Hence δ>√(m/u)/2 and u>m/(4δ²). This proves the first bound.

### 3. Eliminating redundant coordinates

Choose v=ceil(12 ln(2B)/δ) original coordinates independently, with replacement. Use the sampled subsequence of each address as its new address. Each original far pair agrees on at most a δ fraction of coordinates. By binomial domination and the multiplicative Chernoff inequality, the probability that a given such pair agrees on more than 2δv sampled coordinates is at most exp(−δv/3). A union bound over at most B² pairs is strictly less than one. Some projection therefore preserves all original far pairs at tolerance 2δ, allowing extra pairs.

Fix this projection once. Each original query set is still permitted, so each decoder can ignore extra entries and use its original rule on the same hint. This gives a scheme of width v, tolerance 2δ, and b≤δB≤2δB. Applying Part 2, v≥c(2δ)⁻² log(1/(2δ)) for small enough δ and absolute c>0. The choice of v implies the claimed log B lower bound. The proof uses existence of the projection and incurs no assumption about efficiently constructing it.

### 4. Checking the upper bound and the model boundary

In Theorem 8 of Mazor–Pass, positions correspond to k-subsets of a 2k-set, u=2k and B=binom(2k,k)≥4^k/(2k+1). The hint stores integer counts for subsets of size at most k−floor(δk)−1. The cutoff is strictly below (1−δ)k. The binomial tail bounds the number of such subsets by 4^k exp(−δ²k/2). Each count fits in at most 2k+1 bits. The resulting hint fraction is at most (2k+1)² exp(−δ²k/2). Taking k=ceil(32δ⁻² ln(1/δ)) makes this at most δ for sufficiently small δ. Thus u has the asserted order and log B is O(δ⁻² log(1/δ)). The decoder and alternating-sum identity are given in the cited theorem. [Construction and proof](https://eccc.weizmann.ac.il/report/2026/347/download/)

A compressed representation may describe a huge fixed database initialized on sparse, repeated, or correlated inputs. The length lower bound assumes correct decoding on **every** binary database. The general primitive has this contract even when a SAT application calls it on a much smaller family. Proving that faithful recovery or counting on that smaller family is just as costly would require a new argument. The bound also leaves open a direct geographic scheme that dispenses with binary RIR. A concrete test shows how much the input family can matter. With one-bit addresses 0 and 1 put the same arbitrary data bit at both positions. Each decoder can read its complement address and copy the answer, using zero hint bits for every δ>0. For 2n positions the same example works with n complementary pairs and fixed partner queries, even with all first addresses 0 and all partner addresses 1. The unrestricted model requires independent bits at those positions. Turning duplication into an algorithm would also have to satisfy the GIR placement constraints and account for the resulting consistency conditions in the count. This is the precise point where this route stops short of a SAT time lower bound.

### Verification

A separate reviewer checked the side-information model, strict distance cutoff, rounding, repeated addresses, length bound, cap moments and projection direction. [FarDecoding.lean](lean/FarDecoding.lean) proves abstract injectivity. [Parameters.lean](lean/Parameters.lean) checks a separate explicit block-cost model with a positive trim and reciprocal specialization. The counting, concentration, asymptotic estimates and transfer from the paper's model were checked on paper. Run `python3 check_caps.py` here for finite exhaustive checks of the strict block tests and a side-information example.
