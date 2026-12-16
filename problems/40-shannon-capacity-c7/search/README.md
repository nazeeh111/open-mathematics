# Reproduce the search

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
python3 -B search/variants.py .work/ordinary.json.gz .work/cuts .work/variants .work/final.json.gz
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

[The remaining choices](variants.py) use two further cuts. At widths three and four the donor consists of one product, the ordinary power in stored coordinates. The respective weights are $18874601J+1000000Q$ and $15878019J+1000000Q$. The extra last argument to the cut executable sets the coefficient of $Q$, which otherwise defaults to one. The two cuts have separate caches. The 89-row and 126-row outputs lose words but enlarge the outside parts.

For placement, extend the comparison graph to all positions and omit the 43 paths already assigned ordinary parities. For a connected component let $x$ and $y$ total the original context counts at its outside and inside vertices. Choosing the new book at all its vertices has linear score $(x-y)\Delta Q+y\Delta J$. Five components have positive scores. The 100 width-three and 12 width-four substitutions are recorded under `variants`, with addresses relative to the original tokens. Products may have several changed factors. Recompute the full count including their interactions before accepting.

The search can take much longer than checking the supplied witness. To compare two copies independently of gzip headers, compare the decompressed JSON or run the two verifiers. No search executable is imported by either verifier.
