# Can a single result break more cycles than it creates?

[Interactive guide](https://nazeeh111.github.io/research/adams-tournaments/) · [Illustrated paper](windows.pdf) · [XeLaTeX](windows.tex) · [Source and checks](windows-arxiv.tar.gz) · [All 160 totals by length](windows-counts.txt)

**Partial results.** The existence question is open in general. Everyone plays everyone else once, with no draws. A cycle is a closed sequence of wins, such as A over B, B over C and C over A. No player can repeat before the loop closes. Starting at a different point on the same loop does not change its count. The question includes every length, from three players up to the whole field.

## Why the longer loops matter

In the eleven-player example, five triangles use the game **0 → 1**. No other game belongs to more than four. Flip this game and one fewer triangle remains. Every length up to eight goes down. Then the longer cycles overturn the result.

![Reversing 0 over 1 removes a net 94 cycles of lengths three through eight and adds 110 of lengths nine through eleven. The total rises by 16.](windows-example.svg)

The original tournament still has **20** successful choices. This example rules out a way of selecting a game. An actual counterexample to Ádám's question would need to resist all 55 choices.

| Players | Before | After reversing 0 → 1 | Another choice | Its total | Decreasing games |
|---:|---:|---:|:---|---:|---:|
| 11 | 10,249 | 10,265 | 0 → 2 | 5,893 | 20 of 55 |
| 15 | 54,650,366 | 56,467,557 | 1 → 3 | 51,056,193 | 90 of 105 |

Both tournaments are **prime**. This means no proper group of at least two players has the property that every outsider either beats them all or loses to them all. The [complete results](windows-counts.txt) begin each example with one integer per player. In the integer for player *i*, bit *j* is one exactly when *i* beat *j*. Each line after the header gives the original winner and loser, the number of triangles containing that game, the new total and the new counts by length.

## Three ways to narrow the search

**1. Look for a game well ahead of the others.** Suppose one game belongs to more than twice as many triangles as every other game. Flipping it strictly decreases the total. To see why, call the winner X and the loser Y. If X beats Z and Z beats Y, each triangle Y → W → X → Y gives a triangle on one of the two games involving Z, depending on which of Z and W wins. One of those games would therefore have at least half as many triangles. This is impossible.

So there is no such Z. Every longer path of wins from X to Y can now be used from Y to X with exactly the same interior. This pairs each new cycle with a distinct lost cycle of the same length. All the old triangles on X → Y are left over. The proof gives a strict decrease.

Theorem 7.1 shows that **every smaller strict factor fails**. There are arbitrarily large prime examples in which the leading game has almost twice the next largest count, yet reversing it increases the count separately at every length. The 15-player example illustrates the sign. The theorem leaves equality at a factor of two undecided.

**2. Compare triangles with disjoint games across a cut.** Line up the players in any order. Look at a consecutive group. Place a cut anywhere through it or at either end. Count the largest set of left-to-right wins across that cut in which no player appears twice. This is a matching. Take the maximum over the cuts, using the entire tournament at every cut, and call it *k* (at least one by convention).

Now fix any game, even one whose players are outside the group. Count its triangles with a third player inside the group. Theorem 1.1 says that in a tournament with no decreasing game this count is at most

$$k\exp(O(\sqrt{\log(2k)})).$$

The bound is independent of the number of players inside and outside the group. The paper gives explicit constants, which are very large. At fixed *k*, enough triangles of this kind force a decreasing reversal. The proof searches a set of games. It need not choose the one used to find those triangles.

This extends the [earlier score-order argument](sparse.md) to an arbitrary local order with a cut matching bound. Section 6 constructs prime tournaments with any prescribed number of distinguished players. In those constructions, once each group is sufficiently large, **each distinguished player has at least eleven successful wins and eleven successful losses to reverse**. The proof applies the test separately to the two halves of the group. Translation symmetry supplies the multiplicity of eleven. With arbitrary changes strictly inside either exterior side, the argument guarantees at least one of each kind.

**3. Compare the largest triangle count with the lowest score.** Let *r* count the most triangles through one game in the entire tournament. Let *d* be the fewest wins by any player. In a strong tournament of order at least three, where every player can reach every other by a sequence of wins, put $s=2r-d-1$. Theorem 8.1 proves $s\ge0$ and, when $s\le d/512$,

$$n\le 2d+1+2s+30s^2/d,\qquad \max_v d_v\le d+4s.$$

Here $d_v$ counts wins by *v*. Thus a triangle maximum close to its lower bound forces the scores to be close together. The [earlier distance theorem](dense-cuts.md) gives a decreasing reversal at sufficiently large orders in this range. If $s=o(d)$, the [near-regular theorem](score-gaps.md) also specifies a game, at sufficiently large orders. It maximizes the loser's win total minus the winner's.

Proposition 8.3 gives a finite restriction, using the [census](thirteen.md), the [low-degree result](shell.md) and the [cut bounds](terminal-cuts.md). In any strong counterexample, at least one lowest scorer beats somebody in a game belonging to at least four triangles. The reverse statement holds for losses at a highest scorer.

## Testing the two prime obstructions

In the [certified tournaments](basin-cuts.md), all three games on 0, 1 and 2 increase the total when reversed. Compare one with a game belonging to the largest number of triangles.

| Players | Before | After 0 → 1 | After 0 → 4 |
|---:|---:|---:|---:|
| 18 | 188,912,652 | 188,917,865 | 130,964,131 |
| 27 | 190,993,844,628,354 | 190,993,904,768,269 | 155,146,724,516,343 |

For the whole tournament the three games 0 → 4, 1 → 5 and 2 → 3 tie for most triangles. All three work at both orders. We also tested every nonempty interval in increasing order of wins, breaking ties by increasing player number. Only the third player of each triangle had to belong to the interval. Every game was eligible. In both tournaments the intervals on which **none** of the maximizing games helped were exactly {0,1}, {1,2} and {0,1,2}. The sufficient size threshold in Theorem 1.1 is never met here. [Full calculation](windows-check.txt)

## What was checked

The [archive](windows-arxiv.tar.gz) contains one top-level amsart file with four vector figures, a compiler manifest for XeLaTeX and the verification files under `anc/`. To replay the archive, run the following commands from the extracted directory with ordinary assertions, Python 3.10 or newer, a C++17 compiler supporting `__int128` and Lean 4.33.1.

```sh
xelatex -halt-on-error windows.tex
xelatex -halt-on-error windows.tex
xelatex -halt-on-error windows.tex
cd anc
python3 -B windows-replay.py --lean
```

The same replay runs from the repository problem directory. Omit `--lean` for the counting tests alone. Set `CXX` or `LEAN` to select an executable. To build and check a new bundle in the repository use Python 3.12 or newer and `python3 -B dense-bundle.py --paper windows --engine xelatex`. The distributed PDF was compiled by Tectonic with its XeTeX engine from the unpacked archive. All 24 pages were rendered and inspected, including the figures and bibliography. The archive contains all the source needed for the four drawings.

* [Direct counts](windows.cpp) root each cycle at its least label and recount from scratch after every reversal. [A second check](windows-check.py) starts paths at every label. [A third check](windows-walks.cpp) uses inclusion-exclusion on walks, plus direct recursion for selected cases. The three checks agree on every length at every reversal of both small examples.
* [The interval audit](windows-audit.py) checks all 735 intervals in the four specified score orders by a separate search for disjoint games and covers. It also tests the block construction, the table of path reconnections and the 5,040 relevant orders. The original [order-18](score-basin-W.cpp) and [order-27](score-basin-harden-all.cpp) programs regenerate the labelled reversal tables. The second uses the [supplied baseline](score-basin-harden-check.txt). The [earlier audit](shell-audit.py) independently checks basin counts from disjoint paths.
* [The score tests](windows-scores.py) check exact inequalities on 32,768 labelled six-player tournaments and test the balance equations on orders 1,030 and 1,031. These are controls on the proof, with no estimate of the first order where an asymptotic conclusion applies.
* [Lean 4](lean/Windows.lean) proves the sufficient triangle comparison on a count rooted by the two players, a comparison at each length without a shortcut, the endpoint identity for lists of paths, the orbit calculation with prescribed endpoint permutations, a row comparison, numerical bounds and a four-player recount. The [eleven axiom reports](windows-axioms.txt) contain only standard Lean axioms. There is no `sorry`, custom axiom or native decision procedure. Section 9 explains why this count agrees with counting cycles up to rotation. That identification, the global path transformations, the prime families, the score-stability proof and the finite enumerations remain outside this Lean file. The [existing development](lean/dense/README.md) uses the original arc-set definition.
* Separate Codex reviews checked the interval proof, prime construction, threshold examples and score argument. The review led to explicit inverse counts in Section 3, a distinction between existence and symmetry in Section 6, and using both half intervals. These are internal checks, with no external peer review claimed.

## Open case and credit

The local bound still allows many independent rises near every large collection of triangles. The score argument still allows $2r-d-1>d/512$ in both orientations. A smallest counterexample must also pass the earlier small-degree, module and cut tests. There is no proof here covering all such prime tournaments.

Nazeeh Abdul-Hadi chose the question and its counting convention, directed the prime-tournament investigation, and requested independent checking, tests on both obstructions and the public materials. OpenAI Codex developed the proofs, software, Lean checks, figures and text. [Prior work, source checks and the remaining case](reversal-status.md)
