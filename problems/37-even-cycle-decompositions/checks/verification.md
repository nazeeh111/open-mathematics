# Independent replay

Run the readers from this directory. They check the positive certificates and the underlying catalogues without a solver. Keep the accompanying `../arms.tex` beside this directory for the short routing check.

```sh
sh verify.sh
python3 example.py
```

Use GCC or Clang with C++17, 32-bit unsigned bit operations and unsigned 128-bit arithmetic, Python 3.10 or later, a POSIX shell, gzip, awk and diff. Set `CXX` to the path of the compiler if necessary. Use a writable directory and allow several gigabytes of free space for unpacked streams and canonical strings. The order-17 step needs the pinned `genquarticg` or its cached graph streams as described below. No network is used during verification. Each script returns nonzero on failure.

| Command | Coverage |
| --- | --- |
| `sh verify.sh` | All computational checks for the order bound, including the full order-17 catalogue, the exceptional order-19 assemblies and the no-hexagon branch through 23. |
| `sh verify.sh --through22` | The stages needed for the bound through 22, using the supplied files alone. This skips the large order-17 catalogue, the order-19 assemblies and the final order-23 completion search. |
| `sh verify.sh --small` | Integration test only. Restricts the first two catalogues to order nine, the order-16 and order-17 readers to control cases, and the completion search to order 16. Checks the full two-distinguished-vertex case and the short routing table. |
| `python3 example.py` | The separate example illustrating the two-layer obstruction. |

The shell controls test rejection of missing and duplicated rows, invalid rank witnesses, nonsimple circuits, insufficient sign coverage, incorrect parity and missing witnesses. The signed atom and six-terminal stages consume the exact ordered outputs of the selectors. The other parts use graph identifiers or manifest-checked streams. The proof for each reduction is in the paper. There is no dependence on a failed search for a decomposition.

## Catalogue

`data/quartic.g6.gz` contains simple quartic graphs of orders 5 through 15 in graph6 short format without a header. This includes disconnected graphs. Each line starts with order plus 63 and continues in six-bit units, most significant bit first, with the same offset. In order, the bits refer to pairs (i,j) for j increasing from 1 and i increasing from 0 to j−1. Final padding is zero. The representatives came from `genquarticg n` for each n with no connectivity filter, in [nauty 2.9.0](https://github.com/lonnen/nauty/tree/3915d891af81630853ab485f2696828a31253cd9).

`catalogue.cpp` validates the format, degrees and lengths. It does three checks.

1. Each input graph has its own canonical code. To compute it the reader orders initial cells by closed-walk counts, refines by neighbour counts and branches on every member of a smallest unresolved cell. It minimizes the resulting ordered adjacency strings. Ordered cell selection is invariant under isomorphism, and all leaves with a given string correspond bijectively to automorphisms of the input. Thus the number of leaves realizing the minimum is the group order.
2. The sum of the orbit sizes equals a fresh labelled count of graphs of each order. To get this count the reader removes a fixed vertex of highest residual degree, tries every possible number of neighbours of each current degree, multiplies by the binomial choices of their labels, reduces their degrees and recurs. Each labelled graph specifies one of these choices uniquely at every step. All counts fit in 128 bits since even the set of unrestricted simple graphs on 15 labels has size 2^105. The combination of the two checks rules out omissions as well as duplication.
3. Enumerate the vertex subsets omitting the last vertex, one shore per cut. Adding vertex v to S increases the boundary size by 4 minus twice the number of neighbours of v in S. Keep a graph exactly when every cut with at least two vertices on either side has size at least six. All singleton cuts have size four. These records, in the original order, are the atom list for the second reader.

`data/mass.txt` gives the number of isomorphism classes, labelled graphs and selected atoms by order. Four-regular simple graphs have at least five vertices. In a complete splitting of a 4-edge-connected quartic graph, the only additional terminal graph is the doubled triangle, handled without enumeration.

## Positive certificates

There is one line of `data/atoms.proof.gz` per selected graph. Its fields are the matching graph6 identifier, a nonnegative dictionary prefix length, then the necessary explicit records in increasing index order. Each record consists of an index, a positive count and that many decimal transition words. Zero denotes the graph itself. Index 1+3v+p denotes the graph obtained by deleting vertex v and connecting its neighbours by pairing p. Number vertices and edges from zero. Use edge order from graph6, filtering absent edges. In a smoothing keep the other vertices and edges in order, then append the two new edges, the pair containing the first incidence first. Parallel edges remain distinguishable.

The reader `replay.cpp` reconstructs every assertion. See the paper for the mathematical proofs that the local tests suffice for the unbounded family.

- Each line of `data/dict/n.txt` is a subset mask with bit v for vertex v. The number of set bits must be floor((n−1)/2). The prefix bounds work per record. The lists need no completeness or randomness assumption.
- The search uses an Euler tour to coordinatize the even edge sets modulo complementation. The reader uses a last-to-first spanning tree and its fundamental cycles, dropping one chord in that quotient. It performs binary elimination with the opposite pivot order. A full basis or a family of hyperplanes whose complements have empty intersection proves the stated universal assertions. Each root requiring a prescribed pairing is covered using subsets containing that root. For a smoothing the reader also imposes the equality of the two occupancy bits in the first new pair.
- A word encodes the pairing of the four increasing incident edge indices at every vertex. Ternary digit v, starting with the least significant, is p in {0,1,2}. Pair local positions 0 and p+1 and pair the other two positions. Equivalently take the bitwise exclusive-or of each position with p+1. Every cycle partition determines these pairs since two different simple cycles pass through every vertex. Conversely following each unused edge and the prescribed successors gives all closed trails. A repeated vertex within one orbit disqualifies the word. The reader traces all the edges of every supplied word. No candidate cycles are assumed absent, and there is no upper bound on the number of cycles used to establish decomposability.
- For tests still required, the reader checks all signing classes using the chords of its own spanning tree. Each even-total signing can be switched to zero on the tree. The first n chord bits are then arbitrary and the last is their sum, with n the order of the graph under test. The bit-parallel tables evaluate exactly these assignments. For a prescribed pairing the reader requires a word with all cycles off the root balanced. For every class without an exhibited balanced partition it recomputes all repairs from the supplied words. It checks for the requisite clique off every root, or a discrepancy cycle on the repairable vertices of the smoothing, using the sign equations on that induced subgraph. At each root at least one smoothing must have balanced witnesses for all classes without repairs.

The columns in `data/coverage.txt` count atoms, atoms requiring explicit records, transition words, classes using the repair test on the original, classes using it on indexed smoothings, and unresolved tests. The last column must vanish. The two repair counts describe these certificates. They do not assert that no direct balanced partition exists for those classes. The shell controls check omitted and duplicated input graphs, missing and extra proof lines, a nonsimple transition, insufficient signing coverage and an erased rank prefix.

## Optional atom witness generation

```sh
python3 search.py my-checkpoints --first 5 --last 9
python3 search.py my-checkpoints
```

The first command is an optional smoke test. The second covers the full range. Use a single writer per directory. A directory keyed by a hash of the program sources and selected catalogue holds the binaries and checked batches. Repeating the same command skips completed batches, and a partial final record is discarded before resuming. Retained lines must have the expected graph keys. Use a fresh directory for an independent run. `verify.sh` always verifies the supplied data from scratch.

`certify.cpp` finds linear witnesses first. Where needed it grows simple paths from a chosen unused edge, closes a cycle and recurses on the unused edges. Every simple cycle partition has a unique member containing that chosen edge. Taking both possible next edges whenever available and in general all unused continuations can therefore reach any such partition. To find one balanced witness it suffices to close balanced cycles. The full fallback also permits unbalanced cycles for local repairs. Search order and early stopping affect which positive witnesses appear. Some supplied batches were produced before adding an early-exit search for large smoothings, so regeneration need not give identical bytes. Independent verification depends only on the mathematical checks above.

## Strong decomposability at order 16

The eight archives `data/strong-00.txt.gz` through `data/strong-07.txt.gz` together form a separate proof stream. Each row is a 21-byte graph6 key, one space and a decimal integer. A vertex mask uses bit zero for vertex zero. The sign of the integer determines the record type.

- A positive mask gives eight vertices. `strong-search.cpp` uses the two occurrences of each vertex in an Euler tour. The proposed set must give a nonsingular binary matrix of interlacements with the other eight vertices. The independent `strong-replay.cpp` ignores the tour. It checks that the two induced subgraphs are forests with the same number k of components, and that the k by k matrix counting edges between opposite components modulo two has rank k−1. Section “One more order for strong decomposability” proves why this certifies the full basis.
- A negative integer specifies the negative of a mask for a shore of size 2 through 14. The reader counts the crossing edges and requires at most four. Such a graph is outside the atom claim.
- Zero is followed by a positive word count and that many decimal ternary transition words, with single spaces between fields. The same incidence order and local partners as in the smaller atom certificates are used. The search grows cycles and constructs a partition for the next uncovered class. The reader follows the words, checks every orbit and tests all 65,536 even signing classes relative to a spanning tree built in reverse edge order. Every class needs a fully balanced partition.

The first and third types also require connectivity. Regardless of the type, all input graphs undergo isomorphism and mass checks. Here the initial colours use the third and fourth diagonal walk counts. Refinement uses all current cells simultaneously, one base-16 digit per cell. The 120-bit adjacency code, orbit sizes and labelled mass use exact arithmetic. Sorted canonical codes must be distinct. The sum of orbit sizes must equal the degree recurrence at order 16 and the audit totals must match `data/strong.txt`.

The full command `sh verify.sh` checks the concatenation directly. In a segmented replay, run `strong-replay --part part.bin` on each piece of the text stream, checking each exit status. Only after every part succeeds, run `strong-replay --merge` on **all unchanged outputs** in the same environment. The intermediate files are native binary records, each with two 64-bit halves of the canonical code, the group order and the record type with word count. They are local scratch data. A merge alone cannot authenticate their contents. The recorded segmented check compared SHA-256 hashes on both sides of each handoff, then compared the decompressed publication files byte for byte with the verified input streams.

For optional regeneration with nauty, the original list used the 48 residue classes `genquarticg 16 i/48` for i from 0 to 47. Keep independent class outputs and publish an output only on successful exit. The following creates one such unit from this directory. The search is also valid on shorter disjoint batches. The proof uses only successful records and the reader's independent completeness check.

```sh
set -e
c++ -std=c++17 -O3 strong-search.cpp -o strong-search
c++ -std=c++17 -O3 strong-replay.cpp -o strong-replay
genquarticg 16 0/48 > zero.g6
./strong-search < zero.g6 > zero.proof
./strong-replay --part zero.bin < zero.proof
```

The three example rows in `data/samples16.txt` exercise all types. The controls reject a wrong mask size, incomplete signing coverage, a duplicated part and the incomplete labelled mass of the sample itself.

## Strong decomposability at order 17

The list has 86,223,660 rows. To keep its 2,155,591,500 bytes of graph6 out of the archive, `order17.py` reconstructs those bytes in parts. Build `genquarticg` from the exact nauty 2.9.0 revision used above. The host here was a 64-bit machine. An example starting in this directory is

```sh
set -e
git clone https://github.com/lonnen/nauty.git nauty-generator
(
  cd nauty-generator
  git checkout --detach 3915d891af81630853ab485f2696828a31253cd9
  ./configure
  make genquarticg
)
GENQUARTICG="$PWD/nauty-generator/genquarticg" sh verify.sh
```

For each of the 22 classes in `data/order17.txt` the script runs `genquarticg 17 r/m` with the indicated residue r and modulus m. Alternatively set `GRAPHS17` to the absolute path of a directory containing all these raw streams, named `0000.g6` through `0021.g6`. The SHA-256 digests in the manifest cover the exact graph stream and the **uncompressed** ASCII proof stream in that order. They check positioning. The independent completeness test below still runs on every graph. Different generator versions or options may change the order.

The i-th graph in a stream takes the i-th line of `data/odd-NNNN.txt.gz` for that stream. The first integer determines the case.

- A value greater than 1 is a mask for a seven-element set. In the notation of the paper, the reader computes the three-dimensional kernel by solving incidence equations, fixing one bit to remove complementation. For each vertex outside the set, test the seven nonzero vectors for local constancy. If only one is constant there, add that vector to the list. The test succeeds when none of the eight linear forms takes value one on the entire list.
- A 1 is followed by a count from 2 through 18, then that many such masks. Each contributes vectors to a common list. The reader fixes the last edge bit to zero by complementation and checks inconsistency of the value-one equations in the full edge coordinates. No search for a particular list is trusted. The search uses an Euler tour and interlacement, independently of the incidence solver.
- A negative value gives the negative of a mask for a nonsingleton cut of size at most four, with a nonsingleton complement.
- A zero precedes a positive count of transition words and the words themselves. The reader checks simple cycles and all 131,072 switching classes, as at order 16. Every class must be covered by a balanced partition.

`odd-replay.cpp` canonicalizes each graph using refinement and individualization. On 17 vertices the last row of the adjacency triangle is forced by the degrees, so a 120-bit code suffices. The sorted codes are compared strictly within and across all streams and the orbit sum is compared with the degree recurrence. This verifies that each class occurs exactly once without a completeness or uniqueness assumption on nauty. The paper gives a half-edge bound for the integer sizes. The final totals in `data/odd.txt` count the four cases in the order above, followed by the number of explicit words.

To reproduce just this stage, compile `odd-replay.cpp` with the same flags as the other readers and run `python3 order17.py ./odd-replay empty-directory` on a fresh directory, with the same generator or cache setting. All intermediate records must be generated by successful checks during that replay. The script verifies sizes and digests again before merging. It never reuses pre-existing sorted records as evidence. The recorded calculation used smaller disjoint batches of at most 100,000 consecutive rows, linked by hashes of graphs, proofs and sorted records. The decompressed publication streams were compared byte for byte to the concatenated successful inputs before the global merge.

To generate fresh witnesses, compile `odd-search.cpp` with `-std=c++17 -O3` and run `./odd-search < batch.g6 > batch.proof` on each disjoint batch. Verify with `./odd-replay --part batch.proof batch.bin < batch.g6`. Retain completed batches only and finish with `./odd-replay --merge` followed by every unchanged binary output in the same environment. These native files are scratch data. A single successful batch does not establish coverage.

## Six-terminal shores

The second catalogue, `data/side.g6.gz`, contains the biconnected triangle-free simple graphs of orders 7 through 15 with six vertices of degree three and the others of degree four. Order 7 has no records. The order-6 case is proved in the paper. The representatives came from `geng -Ct -d3 -D4 n m` with m = 2n−3. For orders up to 12 we used minimum degree two and filtered out every graph with a degree-two vertex. For order 15 the 24 nauty classes 0/24 through 23/24 were concatenated in that order. The reader needs no assumption on nauty or its class partition.

`sides.cpp` uses the orbit stream **before** the atom filter from the quartic reader. For each quartic representative it counts matchings of size three whose deletion leaves the required fragment. Whenever a triangle is present the matching must use exactly one edge of it. The search branches on the first uncovered triangle and later chooses the remaining edges in increasing order. A quartic edge is on at most three triangles, so more than nine triangles preclude a solution. The cut argument in the paper permits omitting the final connectivity test for a quartic atom. For every other matching a deletion of each vertex is checked explicitly in the fragment.

The reader checks the supplied fragment catalogue for degrees, girth, connectivity after deletion of any vertex, and distinct canonical forms. It counts all perfect matchings of nonedges on the six terminals with positive count required on every row. The paper proves that every eligible fragment of order greater than six has a completion. Labelled orbit sizes are incorporated in both totals. Their equality rules out any missing fragment. All computations use at most 128 bits. Even the overestimate of 2^105 quartic candidates times 30 choose 3 fits. The last column of `data/sides.txt` counts the fragments passing the subset inequalities of the paper.

`data/ports.txt.gz` gives one integer per **selected** fragment, in the retained order. Bit i is the label of terminal i in increasing vertex order, numbered from zero. Valid labels have odd total, with bit 5 zero. A witness prescribes one parity for each terminal pair by exclusive-or. For each of the 15 matchings we need three simple paths of the required parities, no common edges, and an even-cycle partition of all unused edges.

- `port-search.cpp` grows the three paths in succession and then covers the unused edges. It enumerates matchings recursively at the first unpaired terminal. It tests a new vector only until a matching fails. Only successful vectors are used.
- `port-replay.cpp` independently enumerates matchings by filtering the 720 permutations. It adds three temporary edges joining the matched terminals, even when this produces parallel edges. Each has the required path parity as its sign. An offer is equivalent to a partition into sign-zero cycles with the temporary edges on distinct cycles. In particular a two-edge cycle with one temporary edge represents a one-edge path.
- The verifier extends a partial transition table starting at the greatest unused edge, so the temporary edges are processed first. It allows each unused permanent continuation until returning to the start, rejecting repeated vertices or wrong parity. The test skipping early returns when the current bit is zero uses the fact that the next permanent edge toggles parity. When backtracking, a transition on a previously unused edge may be overwritten. Every valid partition guides one branch. The final table is checked again from the opposite edge order, including all edges, both ends of every transition, simplicity, parity and the separation requirement. `data/ports.txt` gives the verified counts.

To regenerate independently, run the catalogue and selection stages in a fresh writable directory. For example, from this directory with the binaries built as below, replace 15 by 9 for a small run and use only the input rows through order 9. `routes.py` keys the reusable batches by the ordered selection and the sources of the generator and reader. Each 4,096-row batch is checked before becoming reusable. A partial batch resumes from its last complete phase.

```sh
mkdir port-work
c++ -O3 -std=c++17 catalogue.cpp -o port-work/catalogue
c++ -O3 -std=c++17 sides.cpp -o port-work/sides
gzip -dc data/quartic.g6.gz > port-work/quartic
gzip -dc data/side.g6.gz > port-work/fragments
port-work/catalogue 5 15 port-work/atoms port-work/orbits < port-work/quartic
port-work/sides 7 15 port-work/orbits port-work/fragments port-work/picked
python3 routes.py port-work/picked port-work/jobs
```

## Two distinguished vertices

`data/junction.g6` contains the candidate graphs on the ordinary vertices. For orders zero, one and two all possibilities were used. For orders s from three through eleven, the original command was `geng -qt -D4 s m` with m = 2s−4. Some of those rows fail the hereditary density bound and are discarded. The reader `junction.cpp` independently enumerates the required isomorphism classes by vertex augmentation from the empty graph. All final induced subgraphs satisfy the same triangle, degree and density bounds, so this loses none. The canonical order uses degrees and neighbour degree counts, minimizing over ties. Exchanging two still unused vertices with equal open neighbourhoods is an automorphism, so one of those branches suffices.

The reader tries all distributions of the degree deficits and all cuts before consuming any witnesses. It uses the ordered edge lists in `data/junction.proof.gz` as exact keys. Each line begins with n = s+2, then 2n pairs of endpoints, then nine ternary words. Word k, numbered from zero, avoids local pairing k mod 3 at vertex zero and floor(k/3) at vertex one. Outside cycles must be even. If no cycle meets both distinguished vertices, each pair of cycles through a distinguished vertex must have odd total length. The proof of the middle lemma explains the parity corrections when lifting. Each expected key must occur once. Check totals in `data/junction.txt`.

```sh
c++ -O3 -std=c++17 junction-search.cpp -o junction-search
./junction-search < data/junction.g6 > regenerated-middle
```

## Without an induced hexagon

`data/nohex-n.cert` contains graph6 strings followed by ternary transition words. These graphs are labelled completions, with possible isomorphic repetitions. The order of the rows is immaterial. Each graph key must be present exactly once. The independent reader re-creates every required key and traces its word in `partition.hpp`. Both the search and the reader may retain extra cases when later cuts violate the hypothesis. All completions, including extra cases, receive checked decompositions.

The paper proves the lower bound of four squares at a maximum-square vertex and the safety of each refinement. The generator and reader use the same canonical initial labelling, priority rule and choice of initial segments of equal neighbourhoods. These are necessary to match keys. They implement the multiset enumeration, initial density check, square count, six-cycle exclusion and neighbour selection separately. The generator records candidates, and `tour.cpp` searches by paths and cycle removal, independently of transition replay. For each order 16 through 23 a fresh search can run as follows.

```sh
c++ -O3 -std=c++17 nohex-search.cpp -o nohex-search
c++ -O3 -std=c++17 tour.cpp -o tour
c++ -O3 -std=c++17 nohex-replay.cpp -o nohex-replay
./nohex-search --all 22 > completed
./tour < completed > regenerated
./nohex-replay 22 regenerated
```

For resumable generation, `./nohex-search --types 22` prints the retained numerical indices on standard error. Run `./nohex-search i 22` for one of those indices i and keep its output only after a successful exit. Concatenate the completed units and use the same last two commands. Every generated key needs only one decomposition. No negative search verdict is used in the finite result.

## Five exceptional patterns at order 19

The section on four-edge splits through order 26 derives five patterns with a distinguished vertex numbered 0. `apex-replay.cpp` constructs the possible interiors independently of the input by repeatedly adjoining one vertex and every permissible neighbour set. The degree bound and triangle exclusion are hereditary. It keeps one sample per isomorphism class by minimizing a labelled adjacency string after ordering by degree and neighbour degree counts. It checks `data/apex.g6` against the resulting classes. The four pairs of order and edge count are (5,6), (7,10), (7,11) and (9,15). Only (7,10) permits a vertex of degree one.

For each shape on the other vertices, the reader assigns the quotas for edges to the first interior. It then fills all interior vertices in order, also allowing two edges between interiors in pattern 4. All edges avoiding 0 must satisfy triangle exclusion. Every resulting labelled graph must consume exactly one record in `data/apex.txt.gz`. The fields are the graph6 key and two ternary words, first for all negative edges and then with edges 01 and 02 positive. These are the first two incidences at 0. A cycle uses exactly one of them if and only if it visits 0 and the pairing there separates them. The verification requires exactly these cycles to have odd length in the second word. There are 133,008 records and 266,016 words. Counts per pattern are in `data/apex.txt`.

For optional regeneration the search uses permutations of terminal lists and a different path recursion. The following example uses two versions of the path search. The second omits the two lowest edge bits from the parity count. To checkpoint by pattern, give `apex-search.py` one additional argument from 1 to 5 for each separate run and concatenate the successful key streams.

```sh
set -e
mkdir apex-work
python3 apex-search.py data/apex.g6 > apex-work/keys
c++ -std=c++17 -O3 tour.cpp -o apex-work/plain
sed 's/sizeOf(used)%2/sizeOf(used\&~M(3))%2/' tour.cpp > apex-work/pair.cpp
c++ -std=c++17 -O3 apex-work/pair.cpp -o apex-work/pair
apex-work/plain < apex-work/keys > apex-work/a
apex-work/pair < apex-work/keys > apex-work/b
paste apex-work/a apex-work/b > apex-work/pairs
awk 'NF!=4 || $1!=$3 {exit 1} {print $1,$2,$4}' apex-work/pairs > apex-work/words
c++ -std=c++17 -O3 apex-replay.cpp -o apex-work/reader
apex-work/reader data/apex.g6 apex-work/words > apex-work/total
diff -u data/apex.txt apex-work/total
```

## Short routing table at orders 8 and 9

`arms.py` reads the displayed table directly from `../arms.tex`. It requires exactly the order-8 and order-9 rows in the output of `sides.cpp`. For each pairing it checks the fixed edge, the two paths, their parities, endpoint avoidance, simplicity and edge use. It partitions the residue by choosing the least unused edge and trying each ordered tuple of distinct intermediate vertices that makes a simple even cycle containing that edge. Every partition has a unique cycle through the chosen edge, so a successful recursive trace supplies the missing cycles. It also checks the required terminal transitivity by trying vertex permutations. The expected total is 21 routings.

## The 85-vertex example

`example.py` reads `data/example.json` by default. It checks each proposed cycle and compares edge multisets. It also checks simplicity, degrees, triangles, all deletions of up to two vertices, and five units of flow between the endpoint sets of every pair of disjoint edges. This last check is sufficient because both shores of a nontrivial cut of size at most four must contain an edge by quartic regularity. The checker enumerates the perfect matchings of the cubic base. The paper proves why their complements obstruct the two-layer criterion. This example has an even-cycle decomposition.

`python3 example.py --make` outputs a witness. The construction starts with six pentagons covering each base edge twice, selects port swaps to correct parities, and routes each prescribed pair by simple paths. No generation is needed to check the saved cycles.
