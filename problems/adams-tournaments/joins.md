# Which game can we change?

[Paper](joins.pdf) · [XeLaTeX](joins.tex) · [Source and checks](joins-arxiv.tar.gz) · [Exact counts](joins-counts.txt) · [Try the example](https://nazeeh111.github.io/research/adams-tournaments/#groups) · [Handoff](#where-to-resume)

**Ádám’s tournament question remains open.** The [census through 13 players](thirteen.md) settles a finite case. Here is a guarantee with no upper limit on the number of players.

Suppose every player can reach every other by following wins. A **module** is a group that each outsider either beats in full or loses to in full. If one contains **at least 36%** of the players and leaves someone outside, there is a game *between outsiders* whose reversal strictly decreases the total number of simple directed cycles. Each cycle counts once wherever you start reading it.

The [earlier sufficient fraction](module-short-paths.md) was about 47.8%. We do not know the best fraction. By [descent inside small modules](module-bound.md), every proper module of a strong counterexample through order 27 would now have to be transitive. Its size would be less than $0.36\cdot27=9.72$. The census still ends at 13.

## What changes for prime tournaments?

A prime tournament has no proper module with two or more members. Sometimes setting one player aside exposes such a group. We put that player back **before** counting, including every cycle through them.

* With $n$ players in all, a proper module of size $m$ after one deletion suffices if $25m\ge 9n+240$.
* For a local test call the outsiders who beat the group $P$, and those the group beats $Q$. Reverse all directions first if needed so the exceptional player beats at least half the group. Include that player in $P$. Let $t$ be the maximum number of games won by $Q$ against $P$ with no player repeated. For $t>0$, at least one such game works if $2m\ge 3t+8$. With no exception the test is $2m\ge3t-1$.

In the [two 43-player prime examples](loads.md), the most frequently used game fails in the first and succeeds in the second. The local test gives **41 candidates in the first, all successful**, and **40 in the second, 39 successful**. The theorem guarantees a negative sum of the individual changes. The counts tell us how many work. Proposition 8.1 gives prime families of unbounded vertex connectivity.

## Why disjoint paths matter

Any cycle created by changing $q\to p$ uses the new step $p\to q$. If $p$ beats the module and the module beats $q$, we could replace that step by a path through the module. The catch is that some players may already appear elsewhere on the cycle. We must count **all visits together**.

Let $H_k$ count ordered lists of $k$ nonempty paths with no player repeated across the list, using at least a specified number of players. On $m$ vertices, for $1\le k\le m$, Theorem 2.2 gives

$$2(m-k+1)H_{k-1}\le(k+1)H_k.$$

Mark a player who does not start a path. Split just before them, or use them alone if unused. A sum of squares bounds how often different inputs can produce the same output **on average**. Thus $H_k\ge H_{k-1}$ from $m=\lceil(3k-1)/2\rceil$ onward. One order below that, some tournament fails even without a size cutoff. A second count redistributes short exterior paths to give the 36% theorem.

## Choosing one game directly

![Two shortcuts and six returns at game 8 to 9. The total drops by 18,500,798.](joins-example.svg)

Remove players 8 and 9 temporarily. Players 0 through 7 form a module in the remainder. The two shortcut players have three and four wins in that group, and four and three losses. For a uniformly chosen list as above, a specified path ends at a player with $d$ wins with probability at most $1/(1+d)$. The starting bound uses losses. This is Theorem 7.1.

Thus the two shortcut players cost at most $1/4+1/5$ at each end. The sum is $9/10<1$. Both boundary checks in Theorem 7.2 give the same value. That proves descent without enumerating long cycles. The exact count goes from **184,177,626 to 165,676,828**. The [transcript](joins-counts.txt) gives the tournament and all 120 reversal totals.

## Where to resume

A smallest counterexample would have at least 14 vertices and [survive any two deletions](separator-two-complete.md). It must satisfy the [cut](terminal-cuts.md), [score](shell.md) and [local matching](windows.md) bounds. Along growing families the [minimum number of backward games](dense-cuts.md) is subquadratic.

**The missing step is to control the two path directions for some pair in a sparse prime tournament.** For a game $x\to y$, count simple paths $y\leadsto x$ and compare them with paths $x\leadsto y$ excluding the direct step. The first count must exceed the second for at least one game. Closing a path at that game fixes the rotation. Choosing by [scores](gap-pair.md) or by [cycles destroyed](loads.md) can fail.

Both [prime basin examples](basin-cuts.md) of orders 18 and 27 stay prime after **every** single deletion. Formula (15), using just the first and last player distributions, recovers six successful games in each. Yet that test on the entire remainder certifies **none** of the 105 games of W15, where 90 actually work.

<details>
<summary>Why the last attempt with global weights stopped</summary>

Put $G_{ij}$ equal to the number of cycles created by reversing $i\to j$, zero off the arcs. Let $D$ be diagonal with $D_{ii}$ the number of cycles containing $i$. If $Gz<Dz$ for $z>0$, the row of a minimum $z_i$ has fewer total gains than losses, since each cycle through $i$ uses one outgoing arc. This suffices for descent. [Exact checks](path-balance.py) give such weights on both basin examples.

Two proposed ways to prove this universally fail.

* Weight each path or cycle on $r$ vertices by $t^r$. Nonzero leading principal minors of $D(t)-G(t)$ with nonnegative coefficients would suffice. At $t=1$ the positive pivots and nonpositive off-diagonal entries would give a positive solution of $(D-G)z=\mathbf1$ by elimination. But for two increasing chains of sizes 2 and 11 followed cyclically by one player, the coefficient of $t^{42}$ in the full determinant is **−16,192**. Only three-vertex words enter this coefficient.
* Using the ratio of paths starting to those ending at each vertex, singletons included, gives $(Gz)_2/(Dz)_2$ strictly between 1.002926180 and 1.002926181 in the 24-player example in the script.

These failures leave open whether *some* positive vector always works. Neither example refutes the tournament conjecture.

</details>

**Reopen for a comparison that works without uniform groups**, such as a bound on the dependence between the two ends of a path over a common set of games. Another census layer or a smaller constant for large modules would leave that gap.

## Verification

Run the first two commands in the extracted ancillary directory or here. The last is a separate check in this repository. Use Python 3.10+, C++17 and assertions. Set `LEAN` to Lean 4.33.1 or omit `--lean` for the numerical replay alone.

```sh
python3 -B joins-check.py
python3 -B joins.py --lean
python3 -B path-balance.py
```

* [Small counts](joins-check.py) check 195 rational inequalities, two polynomial identities and 1,221,143 nonempty ordered lists on 1,099 labelled tournaments through order five.
* [Numerical replay](joins.py) compares two methods on all 120 reversals in R16. It imports the [earlier reversal totals](loads-counts.txt) and [basin profiles](basin-lengths.txt), recomputing the selected basin changes and checking the resulting totals by length. Their [full audit](loads.md#verification) is separate.
* [Lean](lean/Joins.lean) checks square algebra, selected inequalities, the 195 cases, endpoint comparisons for lists, and structural and numerical facts for R16. The script compares its four lists to regenerated data. [Twelve reports](joins-axioms.txt) use only standard Lean axioms. The counting maps, enumeration from the rows and general theorems remain outside Lean.
* Compile `joins.tex` with XeLaTeX three times. For packaging use Python 3.12+ and `python3 -B dense-bundle.py --paper joins --engine xelatex`. The distributed PDF was compiled by Tectonic from the extracted source. All 22 pages were inspected.

Nazeeh Abdul-Hadi selected the problem, specified the counting convention and directed the prime cases, obstruction tests, independent checks and presentation. OpenAI Codex developed the arguments, examples, code, Lean checks, figures and text. Separate Codex reviews were internal, including a third reconstruction of the R16 counts by inclusion-exclusion. The paper is unrefereed. [Status and references](reversal-status.md)
