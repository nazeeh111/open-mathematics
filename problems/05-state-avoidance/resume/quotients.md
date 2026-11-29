# Quotient reduction and exact pair distances

## The smallest counterexample is primitive

Let π be a surjective projection from Q onto a quotient T, so that π(xa) = π(x)a for every state x and letter a. Induction gives π(xw) = π(x)w for every word w. Strong connectivity and synchronization both pass to T. A word avoiding π(q) in T avoids q in Q. If π⁻¹(π(q)) = {q}, the converse also holds word by word.

If there is a counterexample with the fewest states, it has no quotient with 2 ≤ |T| < |Q|. The conjecture would hold in T by minimality, so π(q) would have an avoiding word of length at most 2|T|−2 ≤ 2|Q|−4. In particular, the conjecture is equivalent to its restriction to primitive automata, here meaning automata with no congruence other than equality and the one-class relation. The quotient retains the alphabet, while each letter can have a smaller rank. Thus a proper quotient with a letter of rank at most three already suffices for the bound in the original automaton, by the [rank-three result](../rank-three.md).

For a fixed q there is an exact reduction even without assuming a bound. Identify x and y if, for every word w, xw = q if and only if yw = q. This is a congruence, since the test for xa and ya uses words aw. Its q-class is a singleton by the empty word. It is the coarsest congruence with this property, since any other such congruence must preserve each of the tests. The resulting quotient preserves the entire language of words avoiding q. To compute it, start with {q} and Q∖{q}, then refine classes by the classes of their outgoing neighbors under each letter. Each strict round adds at least one class, and a stable round makes further splitting impossible. There are at most n−2 strict rounds.

The existing seven-state example with transitions `facdcaa` and `acdefgb` attains 2n−2 for target `a` and has minimum letter rank four. It is primitive. The second letter fixes `a` and cycles `b,c,d,e,f,g`. If a congruence identifies `a` with one member of this cycle, it identifies all states. Any other nontrivial identification contains a pair from the cycle at cyclic separation one, two or three. By rotating it, the congruence contains respectively the pair `{b,c}`, `{b,d}` or `{c,f}`. The first letter sends one member of each pair to `a` and the other into the cycle. Hence every nontrivial identification gives the one-class congruence. The [existing search certificate](../search/exception.txt) records the example, and the [replay](quotients_check.py) verifies connectivity, synchronization, exact distance and primitivity.

## Exact distance for a pair containing the target

Fix q. Let M be the set of letters moving q, and suppose M is nonempty. Put
```text
E = {x : there is an a in M with xa ≠ q}.
```
Use a directed graph on Q with an edge x → xb for each q-fixing letter b. Define L(x) as one plus the shortest graph distance from x to E, with infinity when E is unreachable. Define d(S) as the shortest length of a word avoiding q from S, again with infinity allowed. Then
```text
d({q,x}) = min(L(x), 1 + min_{a in M} L(qa)).
```

Before the first moving letter, the pair contains q. A moving letter a either succeeds immediately or takes the pair to {q,qa}. Stop an avoiding word the first time that its image avoids q. If it uses no unsuccessful moving letter, its length is at least L(x). Otherwise consider its last unsuccessful moving letter a. Its remaining suffix must have length at least L(qa), giving the second bound, including the cost of a. Conversely, a path realizing L(x) gives a valid word. To realize the second bound, start with a. If a succeeds, stop. If it fails, the suffix witnessing L(qa) avoids q from {q,qa}. This also proves the case where both quantities are infinite.

A reverse breadth-first search from E computes all L values. If M is empty, every pair containing q has infinite distance. The formula works without synchronization or connectivity, so the replay checks it on all two-letter four-state transition tables with distinct letters, including automata with infinite distances. It matched 522,240 pair distances computed independently by full subset breadth-first search.

Write F = Q∖E, the intersection of the q-preimages of the moving letters. Every pair with distance at least two is {q,x} with x in F. A shortest pair-avoiding path of length d has d−1 distinct such pairs, so the maximum pair distance D in a strongly connected synchronizing automaton satisfies D ≤ |F|+1. In particular, this bound uses the intersection of all moving-letter fibers. The exact graph formula can improve it further. For example, if some two moving letters a and b satisfy qab ≠ q, then qa belongs to E, giving D ≤ 2.

For a word u of rank at most three, [avoid-or-compress](../rank-three.md) gives a continuation of length at most n−1 that avoids q or leaves a pair or singleton. The exact D above therefore certifies the desired bound whenever |u| ≤ n−1−D. For a word of rank at most two the sufficient condition is |u| ≤ 2n−2−D. These conditions sharpen the corresponding rank-only tests for an individual target.

## Minimum-rank images and mergeable partners

In any complete, strongly connected finite automaton, a state q is avoidable if and only if some word identifies q with another state. This equivalence allows nonsynchronizing automata.

Let r be the minimum word rank. Each letter or word is injective on each minimum-rank image R, because otherwise its application to R would give rank below r. In particular, for any word v of rank r, R meets each kernel class of v exactly once. If q never merges with another state, its class in the kernel of v is {q}, so it occurs in every minimum-rank image. Any avoiding image could be replaced by a contained minimum-rank image by placing a minimum-rank word before its avoiding word. Hence q is unavoidable.

Conversely, if q and x ≠ q merge under a word, find a minimum-rank image containing x by taking an arbitrary minimum-rank image and moving one of its members to x. The resulting image still has minimum rank. The merging word must be injective on it, forcing q to be absent. The replay checks this equivalence for 41,904 targets in strongly connected binary four-state automata, including nonsynchronizing cases.

### An estimate from the rank frontier

For a prefix u with image R of rank r, write Tᵣ for the shortest length of any word of rank less than r, or infinity if none exists. Let μ(q,x) be the shortest word length for merging q and x, with infinity if they never merge. Write δ(R,x) for the shortest transition-graph distance from R to x. If
```text
|u| + δ(R,x) + μ(q,x) < Tᵣ
```
for some x ≠ q, then q can be avoided within |u|+δ(R,x) letters. Follow u with a path z from a member of R to x and consider a word v merging x and q. Both Q uz and Q uzv have rank exactly r by the strict inequality and nonincrease of rank. Thus v is injective on Q uz, which contains x and consequently omits q. The word used to certify injectivity contributes to the inequality, but only uz is the resulting avoiding word.

The transport distance δ(R,x) is at most n−r, since a shortest path from R has no further vertex in R and repeats no vertex. More generally, if a single v merges q with every state in a nonempty set P disjoint from q, a path from R to P needs at most max(0,n−r−|P|+1) letters. An internal vertex of a shortest such path is outside R∪P. Thus rank stability through this many steps plus |v| suffices, and the certificate applies before reaching global minimum rank.

The seven-state example above shows two limits of this route. Its shortest reset length is 17, exceeding its avoiding distance 12. In addition, the rank-frontier inequality fails at every image reached within 12 letters, even if one minimizes transport plus merging cost over all partners. For the earliest image at each rank, the independently replayed numbers are:

| Image rank r | First depth | First depth plus minimum transport and merging cost | Tᵣ |
| --- | ---: | ---: | ---: |
| 7 | 0 | 4 | 1 |
| 4 | 1 | 5 | 4 |
| 3 | 4 | 9 | 9 |
| 2 | 9 | 17 | 17 |

At depth 12 the unique avoiding image is {c,f}. Taking the merging word `BABBA` sends `a,c,f` to `a,a,f`, so it directly certifies injectivity on {c,f} while merging the target with `c`. Its length five only yields equality at T₂ = 17, where the global rank frontier can no longer guarantee injectivity. This separates the frontier test from the actual local action on a specific image.

Even the local test can fail at an optimal avoiding image. On states 0 through 5, take letters
```text
A: 5 4 1 2 2 2
B: 0 4 2 1 0 3
```
and target 2. This primitive, strongly connected, synchronizing example has minimum letter rank four and avoidance distance four. The unique optimal avoiding image is R = {1,4,5}, reached by `ABBA`. A compresses R, while B sends R bijectively to {0,3,4} and fixes 2. Both letters compress {0,3,4}. Thus the only words injective on R are the empty word and B. Neither merges 2 with a state in R. The replay checks all the assertions about the automaton and independently explores the rank-preserving orbit. Any proof based on this local criterion alone would have to find a different, possibly longer, avoiding word.

## Verification

The [Lean proof](Quotients.lean) checks preservation of the hypotheses under quotients, lifting and exact singleton-fiber avoidance, the primitive reduction, and the bounded-word equivalence underlying the pair formula. The [acceptance file](QuotientsAcceptance.lean) states the main signatures independently using `List.foldl` and checks the axiom lists. The singleton-fiber theorem uses no axioms. The primitive reduction and pair normal form use only `propext`, `Classical.choice`, and `Quot.sound`. The separate minimum-rank observation and the explanatory graph corollaries have the mathematical proofs above.

Run from the entry's `resume` directory with the existing pinned Lean 4.19.0 toolchain and Python 3.

```sh
(cd ../lean && lake build StateAvoidance)
entry="$(cd .. && pwd)"
olean_dir="$(mktemp -d)"
export LEAN_PATH="$entry/lean/.lake/build/lib/lean:$olean_dir"
lean -o "$olean_dir/Quotients.olean" Quotients.lean
lean QuotientsAcceptance.lean
python3 quotients_check.py
```
