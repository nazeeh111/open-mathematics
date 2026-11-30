# A binary family with superlinear target avoidance

For infinitely many n there is a complete, strongly connected,
synchronizing binary DFA on n states and a target whose shortest
avoiding word has length Ω(n log n). The construction below also
gives a counterexample to 2n−2 at the specific size 2,200,067.
Existence of its tape is proved probabilistically.

## The two cycles and the gate

Choose a prime m and a positive integer D=11m. Use states q and both
of the following disjoint D-cycles.

- The outer cycle has states u₀,…,u_{D−1}. Its anchors are u₀,…,u_{m−1}.
- The guard cycle has states v₀,…,v_{D−1}. Its anchor is z=v₀.

The clock a advances both cycles and fixes q. Fix F contained in
{0,…,m−1}, with 0 in F. The gate b is defined by

| Input | Output |
| --- | --- |
| q | z |
| v_{D−m} | u₀ |
| any other vⱼ | q |
| uⱼ with j<D−m | u_{j mod m} |
| u_{D−m+i} with i∈F | q |
| u_{D−m+i} with i∉F | u_{2i mod m} |

The gate maps the full state set onto q,z and the m outer anchors.
The automaton is strongly connected. The target q reaches z, whose
cycle reaches the guard phase opening to u₀. The outer cycle can
return to q at position D−m because 0∈F.

Use the notation Gₜ=aᵗb for 0≤t<D. At post-gate images, every
Gₜ sends q to z. The normal phases 0≤t≤D−2m send z to q and
rotate the outer anchors by t modulo m. The remaining phases
D−2m+1≤t<D are called delayed. Write t=D−m+k in a delayed
phase. An outer anchor uᵢ looks up position i+k following the rule

- If 0≤i+k<m, use the corrupted entry at i+k, which sends the
  result to q for i+k∈F and to u_{2(i+k) mod m} otherwise.
- In the other cases, use the normal rotation u_{(i+k) mod m}.

The guard anchor z still returns to q except when k=0, when it
goes to u₀. The word G₀ is a pure swap of q and z. The word G₁G₀
fixes both sentinels and rotates the outer anchors by one. Thus we
can perform any outer rotation and either sentinel swap independently
using normal phases.

## Direct synchronization

At offset k=−m+1 the window uses exactly one corrupted entry, namely
index 0, which maps to q. Precede the window by the normal pure outer
rotation by −k and follow it by the pure sentinel swap. The
resulting action on the m+2 post-gate states fixes everything except
u₀, which it sends to z. Conjugating by normal pure outer rotations
gives the same individual deletion uᵢ→z for every outer anchor.

Apply b first and delete all outer anchors. From the pair {q,z},
the active window G_{D−m} gives {z,u₀}, which the deletion of u₀
merges. This proves synchronization for every admissible F.

## A tape that protects q for K delayed windows

Choose F randomly with 0 forced in and every other coordinate
independent with probability 1/2. Fix an integer K≥1 and assume
m>2ᴷ. Consider a schedule of r≤K delayed windows ending with
offset zero, with an arbitrary outer rotation before each selected
window. The task is to guarantee that some initial outer anchor
outputs q at the final window.

For every starting index x∈ℤ/mℤ, track a hypothetical outer
trajectory through the fixed schedule. Ignore marks in F and
always use the multiplier 2 at corrupted entries. At any look-up,
the input index reduced modulo m is an affine function of x once
the choices of corrupted or normal entries at the preceding
windows are specified. There are at most 2^{j−1} histories before
window j. Every affine function in question has nonzero slope.

A trajectory can produce q at the final window if all previously
queried corrupted coordinates avoid F and the final queried
coordinate lies in F. Delete the following starting indices.

- At most (r−1)2^{r−1} of them have a final query equal to an
  earlier corrupted query. To see this, fix the history through
  the first r−1 windows and an earlier queried step j in it.
  The final input slope is the earlier input slope multiplied
  by 2ᵉ for some 1≤e≤r−1. The positive exponent includes the
  earlier corrupted step itself. Since m>2ᴷ, the slope ratio
  differs from one in the field. Equality of the two affine
  functions holds at at most one x for each such history and j.
- At most 2ʳ−1 trajectories query the forced coordinate zero.
  At step j, a given queried coordinate is possible for at most
  2^{j−1} starting indices, by the affine slopes and number of
  histories.

For each remaining trajectory, the requested pattern has
probability at least 2^{-r}. Its support consists of at most r
coordinates. Any coordinate is queried by at most 2ʳ−1 starting
indices in total. A greedy packing therefore selects at least

```text
(m − (r−1)2^{r−1} − (2^r−1)) / (r(2^r−1))
```

trajectories with pairwise disjoint supports. Their successes
are independent. The probability the schedule fails to deliver an
outer token to q at the last window is at most

```text
exp(−2^(−r) (m − (r−1)2^{r−1} − (2^r−1)) / (r(2^r−1))).
```

The number of schedules of length r is at most
mʳ(2m−1)^{r−1}. This counts a rotation before each delayed window
and fixes the final offset to zero.

## Translating the protection into an avoidance lower bound

Suppose F gives an outer token to q for every listed schedule.
The first gate leaves q and z present. Until q is first lost,
each subsequent gate has q in its input and therefore leaves z
present. A normal phase or a delayed phase with nonzero offset
also sends z to q, so the first loss can occur only at a delayed
phase of offset zero.

Any normal phases between delayed windows combine, on outer
tokens, to a single rotation. The schedule of delayed windows
up to a purported first loss is exactly one of the schedules
considered. A sheltered outer trajectory reaches q at its final
step and contradicts that first loss. Thus any word avoiding q
must have at least K+1 delayed windows. Its length is at least

```text
1 + (K+1)(D−2m+2),
```

because each delayed window costs at least D−2m+2 letters.
Powers of a may be reduced modulo D, and final clock steps do
not affect whether q is present.

For K=4, each failure probability is bounded above by
exp(−(m−39)/960), and the total schedule count is at most
32m⁷. Set m=100003, which is prime by trial division. Here
32m⁷<2¹²⁴<exp(86.8), whereas (m−39)/960>100, so the union
bound is below one. A valid F exists. The automaton has
n=22m+1=2,200,067 states. The length lower bound is
1+5(9m+2)=45m+11, exceeding 2n−2=44m.

For the asymptotic conclusion take K=⌊(log₂m)/4⌋ as m tends to
infinity through the primes. Then m>2ᴷ, the number of discarded
starts is o(m), and the failure probability for each schedule
is at most exp(−m/(2K4ᴷ)) once m is large. The schedule count is
bounded by K(2m²)ᴷ. Since 4ᴷ≤√m, the failure exponent dominates the
logarithm of that schedule count, which is O((log m)²). Thus an
admissible tape exists for every sufficiently large prime m. The
ordinary avoidance lower bound is Ω(m log m)=Ω(n log n).
