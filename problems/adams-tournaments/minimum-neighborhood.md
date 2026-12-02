# An outgoing decreasing reversal at minimum outdegree at most three

**Theorem.** Let x be a vertex of positive minimum outdegree d ≤ 3 in a tournament. Some edge directed out of x strictly reduces the total number of simple directed cycles when reversed. More generally, it suffices that each out-neighbor of x has outdegree at least d. There is no bound on the tournament order.

Write O for the out-neighbors of x, I for its in-neighbors, and R for the tournament after deleting x. If O has a source u, the arc x → u has no two-edge shortcut. Also u beats at least one vertex in I because it beats exactly d−1 vertices in O. This gives a return triangle. The [edge injection](structure.md) proves strict descent. This covers d = 1, 2 and the transitive case for d = 3.

It remains to treat a directed triangle O. For a in O denote its successor by b and the remaining vertex by c, so a → b → c → a. For u in O let Bᵤ be the set of vertices of I beaten by u. Each Bᵤ has at least two elements because u has only one out-neighbor inside O. Vertices of I can have arbitrary relations to the triangle.

## A signed path count

Let Pᵢⱼ denote the number of simple paths in R from i to j with distinct endpoints. By the [pivot cut formula](pivot-cut.md), the sum D of the changes over the three separate reversals x → u equals

$$D=\sum_{i,j\in O,\ i\ne j}P_{ij}-\sum_{i\in O,\ j\in I}P_{ij}.$$

Call paths in the first sum positive and paths in the second sum negative. Their signs refer to this identity, independently of their lengths. A run is a maximal nonempty block of consecutive vertices in I. A positive path uses at most two runs, since it needs a vertex of O before, after, and between runs. A negative path uses at most three. Exactly six positive paths have no run, the three edges and three directed paths of length two in O.

Every positive two-run path has the form u, p, v, q, w where u,v,w are the three distinct vertices of O and p,q are the runs. Removing w gives an injective match to a negative two-run path. Its two vertices of O determine the deleted vertex. In particular **all negative two-run paths using all three vertices of O remain available**.

For the one-run terms, fix a nonempty directed path p in I from s to t, allowing s = t for a singleton. Fix the last vertex a of O before p, which requires s in Bₐ. There are three negative paths of this description, according as the initial O block is a, c a, or b c a. In a positive path the O block after p must start at b or c. Starting at b requires t → b, and yields three possibilities: a p b, c a p b, or a p b c. Starting at c requires t → c and yields just a p c. The resulting signed contribution for (a,p) is

$$e(a,p)=3\mathbf{1}_{t\to b}+\mathbf{1}_{t\to c}-3.$$

Its only positive value is 1, occurring when t beats both b and c.

## Matching the positive one-run contributions

For each (a,p) with e(a,p) = 1, the following constructions supply an unused negative two-run path using all three vertices of O.

1. If p misses any vertex q of Bᵦ, choose the least such vertex under a fixed ordering of I. Use the path **c a p b q**. Its two runs are p and the singleton q.
2. Otherwise p includes all of Bᵦ. If p enters Bᵦ from its complement at any step, split p just before the first such entry into nonempty pieces r and h. Use **c a r b h**. The end of r beats b, and b beats the start of h. The suffix h has length at least two vertices, because its first vertex belongs to Bᵦ and its last vertex t beats b.
3. In the remaining case all of Bᵦ occurs in an initial block of p. Since |Bᵦ| ≥ 2, both the first vertex s and its successor belong to Bᵦ. Remove s to get p′, and use **b p′ c a s**. The first vertex of p′ is beaten by b, its last vertex t beats c, and a beats s.

Each constructed path is simple. In the first two cases the initial O block gives c and a, and the length of the last run distinguishes the cases. Recover p by taking the first run in case 1 or concatenating the two runs in case 2. In case 3 the initial O block has one vertex. The original p consists of the last singleton followed by the first run. These observations prove injectivity across the three constructions.

## Strict inequality

To offset the six positive paths internal to O, consider every singleton p = (s) with s in Bₐ. There are at least six such pairs (a,s). Each provides at least one additional unit of negative contribution.

- If s beats b and c, the one positive unit was matched by case 1. At least two choices of q were available, since s lies outside Bᵦ. An additional choice provides an unused negative path of the same form.
- If s beats b and loses to c, its one-run contribution is zero. The same construction with at least two choices of q gives at least two unused negative paths.
- If s loses to b, then e(a,p) ≤ −2, providing at least two negative units directly.

All additional two-run paths in the first two cases have two initial O vertices, a singleton first run and a singleton last run. Their initial block and first run recover (a,s). The matching above could use such a path only in case 1 for that same pair. Thus the stated extra counts are distinct. This gives D ≤ 0 already. If any Bₐ has more than two vertices, or any pair (a,s) falls in the last two bullets, the inequality is strict.

In the remaining case each s in Bₐ beats the other two vertices of O, so the three sets Bₐ are disjoint. Choose sₐ in Bₐ, sᵦ in Bᵦ and s𝑐 in B𝑐. Then **a sₐ b sᵦ c s𝑐** is a negative three-run path, unused in every earlier comparison. Hence D < 0 in all cases. At least one of the three outgoing reversals strictly reduces the total.

For a cyclic out-neighborhood of order three the theorem proves strict negativity of the sum of the outgoing changes. It makes no simultaneous comparison of the separate length counts. Minimum outdegree four and above can already have a source-free out-neighborhood that is larger than a triangle.

As a finite control, `python3 minimum-neighborhood-check.py` directly recounts cycles before and after each outgoing reversal on all 512 labeled cases with three exterior vertices and at least two exits per member of O. The largest signed sum is −21. For a six-vertex transitive exterior with two disjoint private exits per member of O, the signed sum is −930. [Direct check](minimum-neighborhood-check.py)

[Lean verification](lean/degree-three.md) covers the one-run coefficient and recovery of the matched input from the three constructions. The global strict count is proved above.
