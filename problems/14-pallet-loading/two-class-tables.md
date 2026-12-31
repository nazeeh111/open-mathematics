# Two-by-two vacancy tables in pallet loading

[Paper](two-class-tables.pdf) · [LaTeX](two-class-tables.tex) · [Source archive](two-class-tables-arxiv.tar.gz)

A 56 by 58 pallet and 9 by 10 tiles leave eight unit squares when 36 tiles fit. Count the empty cells using the column modulo nine and the row modulo ten. Each axis has two possible classes, each with four cells. All five pairings occur. A 23 by 25 pallet with 7 by 9 tiles leaves eight cells as well, but the only possible table has two in every entry. Figure 1 in the manuscript shows both physical packings.

## Decision and scope

Use the reduced dimensions in the order W, H, a, b. The tile sides may be in either order. They must be coprime and larger than two. The target is the area bound N rounded down. Let 2S be the leftover area at that count. The supported family satisfies

~~~text
S > 0,   S + 2 <= min(a,b),
(W,H) congruent to (2 sigma, S sigma) modulo a,
(W,H) congruent to (-S tau, -2 tau) modulo b.
~~~

The signs sigma and tau are each the integer 1 or −1. For strict minima the reader infers each sign from both wall residues. The values 2 and −2 coincide modulo four, so the other residue can be decisive. At a tie, specify the two chosen products with the signs option. This decision covers the selected pair of products.

Each row of the mixed table corresponds to a physical column residue. At index i it is i − 1 + sigma modulo a. Each table column corresponds to a physical row residue. At index j it is −tau − j modulo b. The indices start at zero. Every possible table has diagonal entries u and off-diagonal entries v with u + v = S.

A filling sum of a wall is a nonnegative integer combination of a and b equal to that length. At least one representation is necessary for each wall. If either wall has a unique representation, Theorem 1.1 decides attainment with an optional table and an optional count C of tiles of width b. In each positive case either every table with these margins occurs or only the uniform table occurs. C is forced in either case. The proof uses an array with a single diagonal or two cyclic arrays with an optional reflection. One common corner accounts for the difference between adding the two vacancy tables and adding the two rank tables.

For equal signs with several representations on both walls, Theorem 1.2 gives an orientation lower bound and an exact test for equality. It also constructs some larger orientation counts. The reader can return inconclusive outside the proved decisions. It makes no general claim about the largest orientation count, the optimum after failure at N or the unrestricted binary problem.

## Run the standalone reader

Python 3.10 or later suffices with no third-party packages.

~~~sh
python3 -B two_mixed.py 56 58 9 10 --mixed 1 3 3 1 --horizontal 12
python3 -B two_mixed.py 23 25 7 9 --mixed 1 3 3 1
python3 -B two_mixed.py 23 25 7 9 --mixed 2 2 2 2 --horizontal 3
python3 -B two_mixed.py 166 164 7 9 --mixed 1 3 3 1 --horizontal 144 --index 431
python3 -B test_two_mixed.py
~~~

The first example attains 36. The second is impossible, the third attains nine. The last packing has 432 tiles, with the last tile at (157,157), of width nine and height seven.

The Python call solve(W, H, a, b, mixed=None, horizontal=None, signs=None) returns (answer, layout). The answer is True, False or None. Use a pair of pairs for mixed and a pair of Python integers for signs. The reader rejects floating-point and Boolean signs. A successful layout reports count, horizontal and tile(index), with the latter giving the lower left x and y coordinates, width and height of a zero-based rank. The returned coordinates use the supplied reduced units.

## Evidence

The standalone regression computes every mixed table and orientation count attainable on 74 tiny ordered boards by recursively covering the first free physical cell. It checks 1,268 table-and-count queries and includes 32 cases at a tie. It checks both modulus-four collisions and their transposes against the physical recurrence over another 116 queries. Four branches at the ambiguous tie on an 18 by 18 pallet are checked explicitly. Across the regression it checks 2,851 individually placed tiles and 36 large ranks.

A separate comparison uses the two products of the high and low class counts to find the permitted signs independently. It checks both orderings of each pair of inputs, including 858 strict cases, 156 of them with modulus four, and 670 tied cases that require explicit signs. It also rejects 27 invalid sign pairs, including floating-point values on pallets with very large widths. The proof is independent of this computation.

The additional implementation checks use the earlier several_residues.py module.

~~~sh
python3 -B verify_two.py
python3 -B bounds_check.py
~~~

The first comparison checked 8,472 table decisions against the full integer matrix and the absent return edges of a unique wall. It independently painted 420 layouts containing 70,863 tiles and 2,010 vacant cells. Large selections included counts up to 6,145 bits. The second program tested 5,232 orientation identities with several filling sums per wall, including 1,452 fractional return averages and 720 cases with a negative period difference. It checked 4,824 equality decisions and 5,650 choices for the period squares. The [companion guide](several-residues.md) records the checks on the preceding paper.

## Rebuild the manuscript

The archive two-class-tables-arxiv.tar.gz contains only two-class-tables.tex. Extract into an empty directory and run pdfLaTeX three times with shell escapes disabled.

~~~sh
pdflatex -no-shell-escape -file-line-error -halt-on-error -interaction=nonstopmode two-class-tables.tex
~~~

The source includes all three vector figures and the references. No calculation program or external image is needed to typeset the article.
