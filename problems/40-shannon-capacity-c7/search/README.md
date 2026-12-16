# Reproduce the search

## Regenerate the two short families

Run this in the problem directory using Python 3.11 or later.

```sh
python3 -B search/templates.py .work/template-search
cmp .work/template-search/direct.json data/direct.json
cmp .work/template-search/templates.json data/templates.json
python3 -B renewal.py
```

The [optimizer](templates.py) projects the 22,001 placements to their first and last triples. Identical states are merged. There are 625 distinct products. The [additional candidates](pool.json) record the successful projections with free positions and proposals from changes to one or two positions. The two lower-bound checkers use only the selected products. The checks of optimality also use the full candidate list.

A negative entry frees a block. Every product is assigned its count of fixed choices times $3.2588414^h$, with $h$ its number of free coordinates. The program clears a common denominator. It joins two products by an edge when no column fixed in both provides a separation certificate. We solve the maximum weight independent set problem by splitting into components and branching on the inclusion of a vertex. We break ties by the bit mask on sorted tuples of internal state indices.

| Candidates | Conflicts | Components | Largest | Selected |
| ---: | ---: | ---: | ---: | ---: |
| 641 | 421 | 369 | 18 | 433 |
| 650 | 475 | 345 | 26 | 413 |
| 668 | 579 | 339 | 29 | 419 |

The first choice supplies the joint 175-letter filling over the triple $(17,25,88)$. Direct filling favors the 413-product selection. Six changes on pairs of blocks give the other family, increasing the rate when unused positions carry a continuation. This optimization uses a fixed price. Two additional enumerations check the entire interval enclosing the root and check the direct price supplied by the finite fillers. Run them from the problem directory.

```sh
python3 -IB audit/menus.py
python3 -IB audit/split.py
```

The [first enumeration](../audit/menus.py) branches on the closed neighborhood of a pivot. The [second](../audit/split.py) splits on the inclusion of a highest-degree remaining vertex, recording which excluded vertices still need a neighbor. The first cancels coefficients of each power before bounding signed terms. The second cancels only common vertices. Across 339 components, both find 4,447 maximal independent sets and no better choice. This yields a sharp converse for the operations and 668 candidates in the [paper](../paper/templates.tex).

Repeating the command resumes by a digest of the ordered graph, its weights and vertices. A component file is written atomically. Use a new output directory to recompute all optima. Every run compares the resulting files byte for byte with the released data.

## Earlier 700-letter construction


## First code

Start in the parent directory after the public replays described there. Use a C++20 compiler supporting 128-bit unsigned integers. The verification step is independent of this search.

```sh
c++ -std=c++20 -O3 search/context.cpp -o .work/context
python3 -B search/export.py .work/replayed/c22.json.gz .work/slots
for d in 3 4 5 6 7 8 9
do
  if ! test -f ".work/ctx$d.moves"
  then
    .work/context 5000 < ".work/slots/$d.txt" > ".work/ctx$d.tmp" &&
      mv ".work/ctx$d.tmp" ".work/ctx$d.moves" || exit 1
  fi
done
python3 -B search/refine.py .work/replayed/c22.json.gz .work/ctx .work/first.json.gz
python3 -B search/run.py .work/first.json.gz .work/context .work/refine 6 6 7 8 9
python3 -B verify.py .work/refine/best.json.gz
```

The initial ordered source is cycle 22. Preserve its factor order. Each subsequent round interns factors in order of occurrence in its own book. The first pass stores proposals by width. Later passes store completed move sets under a digest of the book, engine, scoring implementation and node budget. Preserve these files to resume. Use a fresh directory when changing the first input or algorithm. The C++ program also accepts start and end row indices after its per-class node budget.

For a row and target slot, list rows separated only at that slot. An added point must evade each such row whose target conflicts with it. Choose a remaining coordinate to separate each conflict, intersecting its permitted control points with the complement of the other factor's closed neighborhood. Search across arbitrary sets of control coordinates. If the new point conflicts with one original target point, restrict the change to a favorable parity of the other coordinates. Partition the remaining product by the first control condition that fails. The part passing all controls receives the substitution. Pure insertions can be appended directly.

The search keeps one proposal per row, then processes proposals in score order and checks separation between fresh parts. The first pass accepted 1, 35, 150 and 643 changes at widths six through nine. The second stage used up to six more passes, stopping a width when no proposal was found. The common width-seven book displaced both special cases by dominance. Exact terminal evaluation also favored the common width-nine book in the final selection. These finite searches establish existence only. The numerical tie-breaking and search limits have no role in the proof.

The resulting count is recorded in [the first report](../data/first.json). To start at this point with the version from Git, run the following from the parent directory.

```sh
mkdir -p .work/refine
git show ccecae49628312830d3a8c348a45c8884de38b85:problems/40-shannon-capacity-c7/data/code.json.gz > .work/refine/best.json.gz
python3 -B verify.py .work/refine/best.json.gz
```

## Combining codes

Keep both the first code and the physical cycle 23 replay. The following reconstructs the changes described in the paper. Run from the same directory.

```sh
c++ -std=c++20 -O3 search/multi.cpp -o .work/multi
python3 -B search/derive.py .work/refine/best.json.gz .work/replayed/c23.json.gz .work/multi .work/combined --through 9 --nine 4
python3 -B search/reflect.py .work/combined/best.json.gz search/motions.json .work/motions .work/moved.json.gz
c++ -std=c++20 -O3 search/cuts.cpp -o .work/cuts
python3 -B search/finalize.py .work/moved.json.gz .work/cuts .work/multi search/steps.json .work/extensions
python3 -B search/roles.py .work/extensions/best.json.gz .work/ordinary.json.gz
python3 -B search/variants.py .work/ordinary.json.gz .work/cuts .work/variants .work/directed.json.gz
python3 -B search/terminal.py .work/directed.json.gz .work/positions .work/earlier.json.gz
python3 -B search/conditioning.py .work/earlier.json.gz .work/cond .work/placement.json.gz 8,3 4,3 6,5
python3 -B search/extend.py .work/placement.json.gz .work/cuts .work/extra .work/final.json.gz 5 6
cc -O3 -std=c11 audit/allpairs.c -o .work/allpairs
python3 -B verify.py .work/final.json.gz
python3 -IB audit/cubes.py .work/allpairs --witness .work/final.json.gz data/verified.json
```

The unit of width here is five coordinates. For a shorter run, put one or more widths between the output directory and the option. A partial run verifies those side codes. Repeat without the width list to reuse the stored work and assemble all seven widths. The key covers the search programs, executable and numerical inputs. Local passes save the proposals for each completed range of 2,048 rows by atomic rename. Interrupting a range leaves that range to redo. Each combined list is saved before beginning the last local passes. The option `--through` selects the largest width receiving those last passes.

For widths 3–5, [the driver](derive.py) pairs each product list with a permutation of its columns. At width 6 it first applies [the two paths](transfers.py) to each column. At widths 7–9, [the C++ search](multi.cpp) improves each input separately before mixing them. It groups new points by the set of old points they would displace, with up to four deletions. A proposal specifies the deleted points, their replacements and the restrictions in all other columns. [The batch step](batch.py) checks that simultaneously added parts separate from each other. [The runner](sweep.py) checks the resulting side code after every accepted batch.

[The mixing step](mix.py) retains the intersection and splits products in the two differences along their conflicts. It solves a bipartite minimum cut, giving each remaining row weight $28J+Q$. For widths 7 and 8 there are up to five rounds of splitting. At width 9, three rounds split products along edges carrying positive flow. The smaller permutations use the same flow rule. The final passes have a budget of 8,000 branch visits per proposal and run for up to four rounds. The exact integer in 700 coordinates determines whether to accept the result.

The width-nine pass count can be set separately with `--nine`. After these passes [the motion code](reflect.py) reads [the ordered choices](motions.json). Each pair specifies a zero-based column and a number of rounds of splitting. The default isometry on the emitted points is $(a,b,c,d,e)\mapsto(4-a,-b,4-c,-d,4-e)$ modulo seven. Optional third and fourth entries select a different signed permutation and translation. Permutations are ordered lexicographically, with the 32 sign patterns ordered by their five-bit mask inside each permutation. The translation uses the same base-seven convention as the points. The driver maps back to stored coordinates after the motion, takes a cut, rechecks the physical products and records the result under a hash of the inputs.

[The sequence of physical changes](finalize.py) follows the [ordered steps](steps.json). A sweep uses the local search again. Each entry in a list of moves pairs a column number or a full permutation of the blocks with the maximum number of splitting rounds. The [C++ cuts](cuts.cpp) refine the two differences along edges with positive flow. The row and flow limits stop further subdivision. They never remove a conflict. Of equally good cuts the program takes the one retaining the most original rows by inclusion. The source side consists of exactly the vertices with no residual path to the sink.

With the selected donors held fixed, the program tries to restore every original word separated from them. It then restores every donor word separated from the retained originals. These are subtractions of closed neighborhoods, with a fallback to the verified cut if the number of fragments exceeds the storage budget. Products with equal entries in every column but one can be combined by union in the last differing column. The driver keeps strict gains in the search score and rechecks the resulting side books. Only the count of the final 700-coordinate code establishes the rate.

For a `columns` entry, [the driver](finalize.py) holds all factors outside one target column fixed. A number denotes the target. A pair denotes the target followed by one conditioning column. The cut takes all occurrences of a point in rows with a common target factor together, further grouping by the conditioning factor when given. Each vertex is weighted by the sum over its contexts. Two vertices on opposite sides conflict if their target points are related and some two corresponding rows meet in all remaining columns. This treats all the implicit contexts at once. Each completed sequence ends with a merge of equal contexts. A limit on the number of atoms or edges can skip an entire proposal. No edge is dropped from an accepted cut.

[The cut for the ordinary parities](roles.py) distinguishes 1,190 occurrences in the six tokens of length 175. For each one it multiplies the other branch sizes on its path and totals the contexts of every terminal use. The vertices carry the gain or cost of choosing the corresponding ordinary parity. In a comparison that depends on a single separating position, switching an outside vertex to ordinary odd can require switching an inside vertex to ordinary even. There are 1,427 such implications. The maximum-weight closed set gives the [43 paths](switches.json). The final grammar check covers every pair, including comparisons with several possible separating positions. The cut serves to propose a set of paths. Its predictions have no role in accepting the certificate.

[The primed alternatives](variants.py) use two further cuts. At widths three and four the donor consists of one product, the ordinary power in stored coordinates. The respective weights are $18874601J+1000000Q$ and $15878019J+1000000Q$. The extra last argument to the cut executable sets the coefficient of $Q$, which otherwise defaults to one. The two cuts have separate caches. The 89-row and 126-row outputs lose words but enlarge the outside parts.

For placement, extend the comparison graph to all positions and omit the 43 paths already assigned ordinary parities. For a connected component let $x$ and $y$ total the original context counts at its outside and inside vertices. Choosing the new book at all its vertices has linear score $(x-y)\Delta Q+y\Delta J$. Five components have positive scores. The [previous version](https://github.com/nazeeh111/open-mathematics/tree/b33fc71904cfa8607cbfde4c169c6612af3f7bab/problems/40-shannon-capacity-c7) uses these five components.

There is a further compatibility between the outside of the original and the inside of the alternative, because the latter lies in the original inside or in the ordinary even set. Keep the directions of the 937 implications among the 681 remaining occurrences of these two widths. Take a maximum-weight closed set for the individual changes. The resulting 104 width-three and 18 width-four substitutions are recorded under `variants`, with addresses relative to the original tokens.

### Refining the choice by terminal row

[The terminal step](terminal.py) uses positions 0, 3, 7, 2 and 1, in that order. Number the products from zero, iterating over parents and then template entries. At a given position join two distinct rows if they have no separating token in any other position of the original expression. Start with the token as each row's label. Replace a label by its original token and the set of current labels of adjacent rows. The respective round counts are 6, 4, 4, 3 and 2. Each position has an independent cache keyed by the input data and programs.

For each final label, give every side-code occurrence a fresh vertex with weight determined by the uses of that label. Take the internal implications for its token. Keep between-token implications for labels joined by an edge. At each width we try a step from original to alternative, when available, then a step to the corresponding ordinary parity. Each step gets a separate cut. The program checks that every occurrence taking two steps also took the first. The resulting 25 versions contain 60 path instructions in total. An empty instruction list uses the original expression.

The sums of the local scores are only proposals. The position graphs omit pairs initially separated in several positions. After combining the changes we recalculate the entire product sum and test every row pair again. Only this complete check certifies the result.

### Recomputing the comparisons after each change

[The placement program](conditioning.py) starts from the 25 versions. A row's initial label is now the pair of its original token and its current version. At one position, keep fixed all other entries, including earlier changes. An edge joins two rows whose other nine entries do not certify separation. For each required comparison choose a current separating block with the fewest implications and descend recursively. A separation that does not depend on any variable is preferable. A site lacking a usable implication can be fixed to its present level.

The recipe `8,3 4,3 6,5` gives a zero-based column and a number of refinement rounds. After the first two steps, tokens 6 and 15 in column 8 and tokens 31 and 3 in column 4 use the original expression on 160, 160, 349 and 349 rows respectively. In column 6 there are then 570 labels, 136,312 site occurrences and 396,601 implications counted by the search. Three further versions give a total of 32 at 28,300 positions. Their rate exceeds $3.258840853818474285442441601139$.

[The extension program](extend.py) adds an alternative at width 5 and then one at width 6. Each cut combines the corresponding physical book and the ordinary power. With the coefficient of $Q$ fixed at $10^6$, the coefficients of $J$ are 15,575,061 and 11,988,526. Width 5 allows six splitting rounds and a completion with limits of 60,000 rows and 95,000 flow edges before a new round. Width 6 uses two rounds and omits completion. For each of these two alternatives, partition any row straddling origins by its ordinary intersection and the intersections with individual old rows outside the ordinary power. Thus a row lies in one old row or in the ordinary power. The two books now have 988 and 8,351 products.

For placement at the new width, keep every current separation between versions in the chosen column. The program tries all ten columns. Width 5 changes columns 0, 3, 6 and 7. Width 6 changes columns 0, 6, 7 and 8. It reassembles the combined changes before accepting a step. This yields 39 position-specific versions in 46,056 positions. The exact count is recomputed from all 22,001 products, including terms with changes in several columns. Both checkers independently verify all pair comparisons.

The earlier `--initial` setting used 13,653,242 at width 5 with four rounds. For that placement, let $a,b$ be the derivatives of the full count in the inside and outside sizes of the width-five alternative. The ratio $a/(b-a)$ determines the revised price. [The comparison program](../preceding.py) computes the derivatives by counting each occurrence with all its surrounding products. It recovers the first four-alternative code from [the original width-five book](../data/initial39.json.gz) and the other unchanged books. The new 988-row book has 17 rows in the ordinary power and 971 remaining rows each lying in one original product. The gain is verified from the complete count.

### Restarting from saved stages

The final data contain all the original side products used in the first 25 versions. To recheck the last two stages independently of the initial searches, use the following commands from the problem directory. The saved profile supplies counts for proposing changes. The final verification recomputes the counts from the points.

```sh
python3 -B preceding.py --export .work/historical
c++ -std=c++20 -O3 search/cuts.cpp -o .work/cuts
python3 -B search/conditioning.py .work/historical/earlier.json.gz .work/cond .work/placement-rebuilt.json.gz 8,3 4,3 6,5 --profile data/placement.json.gz
python3 -B -c "import gzip,json; load=lambda f: json.load(gzip.open(f)); assert load('.work/placement-rebuilt.json.gz')==load('.work/historical/placement.json.gz')"
python3 -B search/extend.py .work/historical/placement.json.gz .work/cuts .work/extra .work/final-rebuilt.json.gz 5 6 --profile data/placement.json.gz
python3 -B verify.py .work/final-rebuilt.json.gz
```

The placement cache is keyed by the input, profile, method, step and previous placement. The cut cache includes the two physical inputs, executable, method and cut parameters. Rerun the same command with the same cache directory after interruption. A cached cut still has to pass assembly. Neither certificate checker imports the search. For equality of witnesses compare the parsed JSON objects, since key ordering and gzip headers can differ. The final uncompressed witness has SHA-256 `5b1a4527dd0643e31ac9e2b479a017c2e5c1eab4048db296cd2cb8a65b7ca5b1`. The uncompressed initial 39-version witness has SHA-256 `70eb5a1aecb84d0d56132df3393df53a8921942c74d02c8e65414497e68a4849`.
