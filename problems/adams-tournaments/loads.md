# The game that breaks the most cycles can leave more behind

[Try the reversals](https://nazeeh111.github.io/research/adams-tournaments/#ranking) · [Illustrated paper](loads.pdf) · [XeLaTeX](loads.tex) · [Source and checks](loads-arxiv.tar.gz) · [All 2,742 reversal totals](loads-counts.txt)

**Ádám’s question is open.** In a tournament everyone plays everyone else once, without draws. A cycle is a loop of wins in which nobody appears twice before the loop closes. Starting the same loop at another player does not change its count. If any cycles exist, can we always reverse one game to reduce their total over all lengths?

One way to choose a game is to find the one used by the most cycles. Every one of those cycles will disappear. What matters next is how many loops the new result creates.

## Two fields of 43 players

All 43 players have exactly the same win totals in the two tournaments. Every result involving player 0 or player 1 agrees. Game **0 → 1** belongs to more cycles than any of the other 902 games in both fields. Flipping it destroys two triangles and creates one.

![The change at each length in the two 43-player examples. For the first, every length through 31 goes down and every length from 32 on goes up. The second falls at all lengths.](loads-example.svg)

In the first field, stopping at length 31 gives the wrong answer. **Adding length 32 alone is enough to turn the cumulative decrease into an increase.** All the longer lengths add to it. The second field loses cycles at every length.

| Tournament | Cycles before | Cycles after reversing 0 → 1 |
|:--|--:|--:|
| First (P43+) | 90,092,196,488,810,397,407,156,313,450,941 | 90,133,303,294,339,293,748,513,515,657,912 |
| Second (P43−) | 90,811,325,550,002,319,961,818,866,283,101 | 89,279,702,563,652,543,896,855,353,925,702 |

Exactly **442 of 903 choices** work in each. For example, reversing 2 → 6 in the first field leaves 81,202,771,458,793,717,784,524,340,479,252 cycles. A counterexample to the existence question would have to resist all 903 reversals.

Both fields are **prime**. There is no proper group of at least two players that every outsider either beats in full or loses to in full. Both remain strongly connected after any two players leave. Removing players 2, 3 and 4 separates the field. Every game has an alternative two-step route of wins in the same direction.

## A smaller example

The opening table of the [paper](loads.pdf) concerns a prime tournament on 17 players with 3,029,900 cycles. Read an arrow from the original winner to the original loser. Each row starts again from the original tournament.

| Game | Cycles destroyed | Cycles created | Change | Cycles left |
|:--|--:|--:|--:|--:|
| 0 → 1 | **756,900** | 758,641 | +1,741 | 3,031,641 |
| 6 → 3 | 727,611 | 257,607 | −470,004 | 2,559,896 |
| 2 → 4 | 504,779 | 130 | −504,649 | **2,525,251** |

Here the leading game is in no triangle at all. The 43-player examples show that asking for a triangle decrease as well still leaves the problem.

## What the proof establishes at arbitrary sizes

Pick any positive whole numbers *m* and *d*. Rank games by how many cycles they destroy. In arbitrarily large prime tournaments one can arrange for **any chosen pattern of increases and decreases** on the first *m* games. Each of those reversals removes a net *d* triangles. The labels of the first *m* games stay fixed. All the players’ scores and all results at their endpoints stay fixed, even as the pattern changes.

The same *m* games still lead when one discards all cycles shorter than any chosen length, even when one keeps only the cycles visiting every player. Each sign persists for every such cutoff. Theorem 6.1 adds a different comparison. There is a positive fraction of the field size up to which **every individual length** decreases for each of those games. The fraction can depend on the parameters. There is no numerical threshold for the first order in these theorems.

The construction can also be required to stay strongly connected after any prescribed number of deletions. It has a positive result of its own. There are at least a constant times the number of players in other games whose separate reversals work for every cutoff. Section 5 identifies them.

### Why the rankings and signs come apart

Two large groups play on opposite sides of a line of *m* + 1 players. A smaller group allows a cycle to return from the second side to the first. Cut a cycle at each visit to that smaller group. The pattern that contributes most often uses both large groups between every two visits.

Inside that pattern, two consecutive players on the line can exchange places without changing the count. Each cycle destroyed has a partner created in the new order. This makes those games rank high and gives exactly zero net change from the leading pattern. A less frequent pattern skips one of the large groups between two visits. A single boundary game now determines whether the exchange is legal. Changing which players of the small group have restricted access to the large groups controls the sign.

The proof that a linear range of short lengths also goes down needs a finer count. It keeps the size of the restricted set close to a balance point. At short lengths, cycles omitting a member of the small group make a larger contribution to the difference. These cycles give a decrease for either choice of sign in the total.

## Tests on the earlier prime obstructions

The games 0 → 1, 1 → 2 and 2 → 0 all make the total worse on the [two earlier prime examples](basin-cuts.md). This time the games used by the most cycles all work.

| Players | Cycles before | One leader | Cycles left |
|--:|--:|:--|--:|
| 18 | 188,912,652 | 0 → 3 | 131,096,703 |
| 27 | 190,993,844,628,354 | 0 → 7 | 146,698,461,879,967 |

At order 27 the leading games change when the minimum length moves from 21 to 22. With lengths 22 through 27 included, the leaders are 15 → 16, 16 → 17 and 17 → 15. Each reversal decreases that count. The [11- and 15-player triangle examples](windows.md) also have successful leaders when ranked by all cycles.

## Verification

The [table](loads-counts.txt) covers eight labelled tournaments. In row *i*, bit *j* is one exactly when *i* beats *j*. A base row gives the total and then the number of cycles at each length, starting at three. Each game row records its two players, triangles destroyed, triangles created, all cycles destroyed, all cycles created and the resulting total. A final group of lines gives the maximizing games and signs for every lower cutoff. The optional chart export includes the exact length profiles as decimal strings. Each game has two endpoint labels and a zero-based index into the array of pairs of space-separated lists of destroyed and created counts.

From this directory, or from the extracted archive’s `anc` directory, use Python 3.10 or newer with assertions enabled, a C++17 compiler supporting `__int128` and Lean 4.33.1.

```sh
python3 -B loads.py --audit --lean
```

Omit `--lean` to run just the counting checks. Add `--chart FILE` to write a fresh JSON file. Set `CXX` or `LEAN` to choose executables. The audit counts cycles through order 18 by direct deletion and reversal as well as by simple paths. At order 27 it checks the earlier totals using a transfer that keeps length. At order 43 a second enumeration roots cycles at special labels and separately bounds every competitor. Two 19-player controls compare every path entry with a direct subset computation.

* [Python replay](loads.py), [path patterns](load_cases.py), [second count](load_audit.py)
* [All paths](load-small.cpp), [independent cycle counts](load-direct.cpp), [order 27](load-basin.cpp), [paths in the two large groups](load-blocks.cpp), [unrestricted path lists](load-packing.cpp)
* [Lean source](lean/Loads.lean) and [13 axiom reports](loads-axioms.txt). The kernel checks the two actual 43-player row arrays, the equality of scores and endpoint games, the triangle calculation, and arithmetic on explicit length lists. It also proves the boundary identities and supporting permutation, coefficient and weight lemmas. The replay checks all ten input declarations against regenerated data. There is no `sorry`, custom axiom or native evaluation. The enumeration from rows to path counts and the asymptotic proofs remain outside Lean. The [earlier development](lean/dense/README.md) treats cycles as sets of arcs.
* Separate Codex reviewers checked the ranking and sign proof, the linear range of lengths and the finite counts. The finite review used walk inclusion-exclusion and agreed on all 182,418 numbers destroyed or created at single lengths. A review finding led to checks on duplicated counts and summaries in the older files. All eleven deliberate alterations were rejected in a subsequent test. These are internal reviews.

For the paper, compile `loads.tex` at the archive root with XeLaTeX three times. The figures are drawn by that source. To package the paper from the repository use Python 3.12 or newer and `python3 -B dense-bundle.py --paper loads --engine xelatex`. The distributed PDF was compiled with Tectonic’s XeTeX engine from the extracted archive. All 20 pages were rendered and inspected. The source bundle includes the checks.

## What remains open

The construction defeats every fixed number of first choices under this ranking. It always leaves other successful games. A smallest counterexample still needs at least 14 players and must avoid the [small module](module-bound.md), [cut](terminal-cuts.md), [score](shell.md) and [matching](windows.md) criteria. These conditions still allow prime tournaments. There is no proof here covering every such tournament.

Nazeeh Abdul-Hadi selected the question, set the cycle convention and directed the prime-tournament investigation, independent checks, obstruction tests and presentation. OpenAI Codex developed the proofs, code, Lean checks, figures and text. This is an unrefereed preprint. [Sources and current status](reversal-status.md)
