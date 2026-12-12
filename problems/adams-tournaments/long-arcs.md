# Long backward arcs and decreasing reversals in tournaments

[Paper](long-arcs.pdf) · [LaTeX](long-arcs.tex) · [Source and tests](long-arcs-arxiv.tar.gz) · [Lean scope](lean/dense/README.md) · [Chain bounds](chain-packing.md) · [Local bounds](unbounded-shores.md)

**Partial result, 12 December 2026.** The tournament question remains open. We count simple directed cycles of every length at least three once up to rotation. Descent means a strict decrease in that total after reversing a single arc.

## What a counterexample would require

In a strong tournament of order $n\ge3$, assume no reversal gives descent. If deleting $k$ vertices leaves a transitive chain with $m=n-k\ge1$ vertices, Corollary 1.2 gives

$$
m\le294912\,k\sqrt{\log(\min(n,5k))}.
$$

This holds for **every** such deletion, with arbitrary orientations involving the deleted vertices. In particular a counterexample with feedback vertex number $k$ has order $O(k\sqrt{\log(2k)})$. Every inclusion-maximal family of disjoint directed triangles has size at least $n/[3(1+294912\sqrt{\log n})]$. Deleting their vertices leaves no triangle and hence a transitive tournament. The constants are sufficient bounds.

A nontransitive prime tournament is strong. Otherwise a nontrivial strong component would be a proper module. The bound applies to primes even with large errors in the chain incidences. Proposition 5.1 constructs such examples with a unique minimum deletion of size $2s^2$ leaving $2s^3$ vertices, increasing minimum semidegree and a two-step shortcut for every arc. The previous quadratic and radius bounds are inconclusive for this deletion. The proof uses one alternating block from [Section 6 of the earlier paper](https://github.com/nazeeh111/open-mathematics/blob/09a1fc9ef7b3a5c7679042086b8385d8f907c74f/problems/adams-tournaments/chain-packing.pdf).

## How the proof works

Assign the chain letters coordinates $i-1/2$ from left to right. A deleted vertex, called a pivot, has coordinate equal to its number of losses to the chain. Given a cut $t$, choose a backward arc $x\to w$ maximizing its span minus one quarter of the larger endpoint distance to $t$. Let $d$ be its span and $K$ the number of pivots within $32d$ of $t$. The local test is $d\ge768K\sqrt{\log(\min(n,5K))}$. Averaging over cuts gives the global bound.

* Each reversal is measured by two path counts. The direct arc is an extra input on the gain side. Closing that input requires at least one new letter.
* In Lemma 3.1, if both ends of the path leave enough space, two letters give a cycle using the original arc. Otherwise we retain a neighboring step and move an arbitrary nonempty subset of eligible letters. The retained step spans a slightly smaller interval. Iterating gives an exponential bound in $(d/K)^2$ on the ratio of the first and last loss sums.
* Lemma 4.1 compares the same counts in the other direction. When both endpoints are present, move the whole intervening segment to a forward crossing, with two new connections. A crossing in the output locates each possible bridge within at most $4K$ positions. All four cases together give a polynomial cost. The two estimates contradict one another.

The decreasing arc belongs to the set $F_M$ of the paper. Its identity can differ from the arc used to define the intervals.

## Exact controls and a failed stronger rule

For the two [prime basin certificates](basin-cuts.md), take the lexicographically first longest chain and minimize the local pivot density among midpoints between consecutive distinct coordinates. Use the smallest minimizing cut. Neither instance satisfies the size test. Both give $M=0$.

| Order | Original cycles | Cut | Maximizer | Cycles after its reversal | Decreasing in $F_0$ | Sum of changes in $F_0$ |
|---|---:|---:|---|---:|---|---:|
| 18 | 188,912,652 | 2 | $2\to3$ | 130,964,131 | 8 of 9 | −363,107,998 |
| 27 | 190,993,844,628,354 | 9 | $2\to3$ | 155,146,724,516,343 | 11 of 13 | −360,672,296,904,382 |

For a shorter chain on the first example the two maximizing arcs have opposite signs. For a unique maximizer that fails without the size hypothesis, take the strong prime tournament with outgoing masks $(182,32,58,115,194,208,7,78)$, labelled from zero, chain $(7,6,2,1)$ and cut $7/4$. The maximizing arc $2\to4$ raises the count from 210 to 211. Reversing $1\to5$ lowers it to 96. The [complete table](interval-choice.txt) gives the totals after all 28 reversals. Thus this example rules out an unconditional selection rule. It satisfies the original conjecture.

The [move checks](interval-moves.py) recount 2,492 individual reversals on labelled order-five tournaments with cycles. They test available transformations on small inputs using a scaled interval step. The [transcript](interval-moves.txt) also includes a test with the actual interval width, eight pivots and 37,748,736 letters. That tournament is specified by its coordinates and a finite list of arcs. The code exercises the first and last transfer, common internal vertex, both letters reused, all four reinsertion cases and the exact last interval. It checks selected paths and cycles in the large instance. No full cycle enumeration there is needed or claimed. The [choice checker](interval-choice.py) compares direct cycle counts with a separate endpoint recurrence for the eight-vertex example. Both programs read the original basin inputs and reversal certificates.

## Reproduction

Use Python 3.10 or later with assertions enabled. Run from the problem directory or the extracted `anc` directory.

```sh
python3 -B interval-moves.py | diff -u interval-moves.txt -
python3 -B interval-choice.py | diff -u interval-choice.txt -
```

The [archiver](dense-bundle.py) uses Python 3.12 or newer. It extracts all members into a fresh directory, checks their bytes and compiles the extracted source. For a local Tectonic installation with its usual bundle run

```sh
python3 -B dense-bundle.py --paper long-arcs
```

The supplied PDF used Tectonic 0.17 and an offline bundle. The final log passed the checks, and all nine pages were inspected visually. The archive includes the manuscript, XeLaTeX compiler metadata, the finite controls, and the four Lean sources and license needed for the new formal checks. No arXiv submission has been made.

## Audit, scope and authorship

Three independent Codex reviews reconstructed the segment move, the iterated comparison and the local strengthening including the prime family. The first review caught a weak estimate for a distant pivot. Lemma 2.2 now uses $D>32d$ and $D-19d>(4d+D)/3$. A separate enumeration tested 4,543 reversals and 68,738 input paths across 1,996 chain instances, including all four reinsertion cases. The proof of the order bound is independent of finite tests.

[Splice.lean](lean/dense/Splice.lean) proves two ordered constructions give a cycle containing the specified arc in the original formalization, with directed segment and distinctness hypotheses. [Intervals.lean](lean/dense/Intervals.lean) checks the span arithmetic, shorter interval implication, subset estimate, iteration and a theorem deriving an actual decreasing reversal from explicit count inequalities. The [full replay](lean/dense/README.md) covers 40 declarations. The axiom reports list only standard logical axioms. The choice and recovery counts, the interval cover and the prime family have written proofs. Neither this full reduction nor the unrestricted conjecture has been formally verified.

Nazeeh Abdul-Hadi selected the problem, prioritized prime tournaments, specified the counting convention and requested independent audit, formal checks and tests on the saved obstructions. OpenAI Codex developed the proofs, programs, Lean additions and manuscript. The formal cycle and path foundations credit @LordMike and @zaileron in [PathBridge.lean](lean/dense/PathBridge.lean).

## Status and sources

The [Open Problem Garden formulation](https://www.openproblemgarden.org/op/adams_conjecture) and the [public Lean target](https://lefttosolve.com/p/opg-adams-conjecture) both concern tournaments. [Thomassen’s oriented graphs](https://doi.org/10.1016/j.jctb.2023.01.005) have missing pairs. The [Reid volume](https://link.springer.com/book/10.1007/BFb0073099) and [two-arc proof discussion](https://math.stackexchange.com/questions/4232909/tournament-strongly-connected-and-arc-reversal) concern earlier results. The [public three-block argument](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/0e9c5e440308f33ccac6becd1f58b47eaeb6f926/attacks_opg/adams_conjecture/output.md) swaps endpoints across cyclically ordered transitive blocks. Its tournament application has three such blocks.

On 12 December 2026 the [public repository](https://github.com/lefttosolve2/open-math-agents/tree/1880068832db6a3ff21f818ab234d0ab22a5dcd7) had proofs under this identifier only for R1.H1, R2.H1 and R3.H1. The [degree-three case](https://github.com/lefttosolve2/open-math-agents/pull/193039) and [arc-connectivity-three case](https://github.com/lefttosolve2/open-math-agents/pull/257394) are credited to @zaileron. The [batch update](https://github.com/lefttosolve2/open-math-agents/pull/270842) concerned R2.H1. Searches of the public proofs, pull requests, graph theory problem trackers, papers and discussion threads turned up no verified resolution or earlier proof of this interval bound. This is a search result, with no guarantee of priority.

A growing family of strong counterexamples must still have $o(n^2)$ backward arcs in a suitable order by the [distance theorem](dense-cuts.md), while requiring many vertex deletions and many disjoint directed triangles. The remaining cases include tournaments in which no transitive subtournament occupies most vertices.
