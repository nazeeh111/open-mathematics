# Cycle descent through order thirteen

[Paper](thirteen.pdf) · [LaTeX](thirteen.tex) · [Source and controls](thirteen-arxiv.tar.gz) · [Lean scope](lean/dense/README.md) · [Question](README.md)

**Computer-assisted theorem, 16 December 2026.** Every nontransitive tournament of order at most thirteen has an arc whose reversal strictly decreases the number of simple directed cycles summed over all lengths, once up to rotation. The unrestricted question remains open.

A smallest counterexample is strong. After taking the converse if needed choose $x$ of outdegree equal to the minimum semidegree $d$. The [degree theorem](minimum-neighborhood.md) covers $1\le d\le3$. At $d=6$ in order thirteen use the [regular calculation](regular-completion.md), which gives a loss of at least 36,493 at **every** arc. The earlier [order-eleven census](eleven-degree-full.md) and [order-twelve result](twelve.md) cover the smaller orders.

## Choosing an arc when the minimum is four or five

At order thirteen, take any $x$ as above with $d=4$ or $5$. Among its out-neighbors take a vertex $y$ with at least two wins inside that neighborhood. Such a vertex exists by averaging. Choose one of maximum **full** outdegree among those eligible. Every tie works.

In a prime tournament every eligible head works. Over all admissible order-thirteen tournaments and all eligible marks, there are nine isomorphism types where the unrestricted choice fails. Every failing reversal has outdegrees four at both ends, two common out-neighbors and a strictly positive change. Each time there is another eligible head of outdegree eight. Eight examples contain a triangle module. The ninth has just two nontrivial proper modules, both pairs. All nine still have descent.

* The [nine complete tournaments](thirteen-audit.txt) use outgoing row masks, with bit $j$ meaning an arc to vertex $j$. They include every reversal at the specified tail and a complete module list.
* The [table of all 702 reversals](thirteen-all.txt) gives the exact total after every individual reversal. Each triple is tail, head, new total. The [recount](thirteen-all.cpp) roots each cycle at the least label and independently verifies every change by depth first traversal of simple paths. The two ties in type 8 also agree.
* At **order fourteen** a prime tournament of vertex connectivity four has eligible heads 0 and 11 at tail 12. The original total is 2,086,869. Reversing to head 11 raises it to 2,094,180, while the larger outdegree choice 0 lowers it to 1,724,347. Of 91 reversals, 38 decrease. [Complete graph and table](fourteen-mark.txt) · [Checker](fourteen-mark.cpp)

## Why the finite search is exhaustive

Remove $x\to y$ and both endpoints. Let $X,Y$ be their two out-neighborhoods among the remaining eleven labels and $P$ the remaining simple path matrix with diagonal ones. Define $W_i=\sum_{j\notin X}P_{ij}+\sum_{j\in X}P_{ji}$. The reversal change is the sum of $W_i$ over $X\setminus Y$ less the sum over $Y\setminus X$. Each weight is positive. For fixed $X,j=|X\setminus Y|$ the largest permissible shortcut weights and smallest permissible return weights give the maximum, including required memberships. The degree and eligibility inequalities force $j\le d-3$ and at least $j+1$ returns.

The [generator](thirteen.cpp) appends two minimum-degree marks to representatives of the 191,536 nine-vertex types, keeps every tie in the rank test and handles converse symmetry. The path matrices use two insertions, the first computing disjoint ordered pairs of paths. The [256 group rows](thirteen.txt) give 578,380,624 eleven-vertex encodings. With automorphism and mark multiplicities removed they represent 28,386,234,618,445,824 labelled bases, matching an independent score-multiset recurrence.

There are [eight groups](thirteen-exceptions.txt) with nonnegative maximum. Their [parents](thirteen-locate.txt) were identified and every test there repeated. The [audit](thirteen-audit.py) tries every admissible $Y$ in each group, including those below the maximum. Among the 554 feasible choices it finds nine exceptions. In one group the marked change is +237 at mask 147 and +193 at mask 163. Inspecting only the maxima would lose a type.

A [second check](thirteen-cross.py) allows **both** neighborhoods to vary. It tries all 31,569 feasible assignments on the eight bases and independently counts paths by choosing the first step. The [results](thirteen-cross.txt) again give nine failures. The same program checks every assignment on each regular extremal base. A [separate count](thirteen-mass.py) gives [nineteen bins](thirteen-mass.txt) with a total of 993,381,079,962,800,559,360 labelled completions at one fixed ordered pair, of which 146,361,600 are exceptional.

The [lower-order controls](thirteen-control.cpp) test labelled masses at orders eight and nine and every single- and double-path entry on twelve selected parents. They compare the optimizer with literal enumeration on 3,293,818 feasible attachments, first with actual paths, then with synthetic weights yielding 5,942 nonnegative groups. [Transcript](thirteen-control.txt)

The [regular replay](thirteen-regular.cpp) uses the path insertion tables on the earlier regular enumeration and recovers all six [sharp bin extrema](regular-completion.txt). The [regular mass check](regular-completion-mass.cpp) and [direct recounts](thirteen-regcheck.txt) verify the sizes and witnesses.

## Testing the rule on the basin examples

The [test](thirteen-basins.py) reads the independently checked orbit totals in both orientations of the two [prime examples](basin-cuts.md). Each orientation has three minimum tails. At order 18 these have degree three, so this is a test outside the degree range. At order 27 each tail has two eligible heads. All eligible choices decrease in both examples. [Every tested choice](thirteen-basins.txt)

| Order | Original | After an outdegree-maximizing eligible choice | After one in the converse |
| ---: | ---: | ---: | ---: |
| 18 | 188,912,652 | 139,033,212 | 131,096,703 |
| 27 | 190,993,844,628,354 | 150,731,476,313,681 | 146,851,027,174,297 |

## Reproduction and scope

Use C++17 with unsigned 128-bit integers and threads, and Python 3.10 or newer with assertions enabled. Run from here or in the extracted ancillary directory.

~~~sh
sh thirteen-replay.sh controls
sh thirteen-replay.sh full 2
~~~

The [replay script](thirteen-replay.sh) checks status, rows and report multiplicities. Only the full computation or equivalent complete coverage of all groups establishes the absence of further reports. The raw search returns one when there are reports. The wrapper checks that all eight expected reports and only those are present. For parallel ranges, the arguments to the compiled search are workers, first group, past-last group and modulus 256. Sort all rows numerically and sort the reports lexicographically in the C locale. Preserve repetitions. The sum of the scaled masses must be 1,982,903,387,530,761,968,025,600.

The [builder](reversal-bundle.py) takes Python 3.12 or later and pdfLaTeX. Run `python3 -B reversal-bundle.py thirteen`. It compares each extracted file and compiles the extracted source. All eleven pages of the final PDF were checked visually. No submission was made.

Independent review of the proof and implementation reproduced the labelled counts, the eight-base cross-check, all 793 reversal totals for the order-thirteen and order-fourteen examples and the regular witnesses. It relied on the exhaustive transcript for other groups. [Marked.lean](lean/dense/Marked.lean), [MarkedTest.lean](lean/dense/MarkedTest.lean) and [Selection.lean](lean/dense/Selection.lean) prove the path identity, positivity, quick tests, existence of a maximizing eligible head and the exchange comparison. The enumeration is external to Lean. [Status and contributions](reversal-status.md)
