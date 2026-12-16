# Verification of the three-row map folding reduction

The result concerns a static stack of all $3n$ cells of a fully creased square grid. The decision input consists of its dimensions and $5n-3$ mountain–valley labels. For height three the word length determines the width. Check an explicit dimension header against that length before discarding it. There are no layer comparisons or instructions about how to move the paper in this input.

[The preprint](https://github.com/nazeeh111/open-mathematics/blob/main/problems/09-map-folding/grid-hardness.pdf) proves NP-completeness by a deterministic polynomial many-one reduction from three-literal satisfiability. Consequently there is a polynomial-time recognition algorithm exactly if P = NP. The proof does not assume P ≠ NP.

## Reproduce the result

Use the problem directory in the repository or the `anc` directory after unpacking the source archive. The Python scripts use only the standard library of Python 3.10 or later. Run with assertions enabled.

```sh
PYTHON_ONLY=1 sh verify-grid.sh
PYTHON_ONLY=1 EXTENDED=1 sh verify-grid.sh .verification/extended
sh verify-long.sh
```

The first command checks the printed tables, all proof traces, constructed solutions and physical regression cases. In the repository it also calls the earlier exact counter. The second adds the complete width-four merge census, bounded graph tests, end repairs, nested instances for minimality, repeated passes, clause switches, a permutation network and all feasible permutations of path stamps through length six. The last command uses a C++17 compiler to check every cell of four long examples, including both in the paper's width table. It needs neither a SAT solver nor a stored copy of all the expanded orders.

For a kernel build, put Lean 4.19.0 on the path. There are no external Lean packages. The script sets the toolchain for Elan from `lean/lean-toolchain` if one is not already specified.

```sh
sh verify-grid.sh
```

The following version additionally checks each CNF with Lean's standard LRAT implementation and builds independent groups of modules concurrently. The LRAT replay requires `leanc` and a working C toolchain. `REPLAY=1` runs [a separate kernel driver](lean/KernelReplay.lean) on the compiled proof modules. It starts with Lean and Std and checks the project's logical declarations in module order. Between modules it retains the kernel environment and clears the elaborator's local name index. This preserves distinct module-private constants. Repeated equation theorems with identical full names must have identical statements and proofs. The driver checks that each resubmitted declaration is present at the end.

Every full Lean build under `verify-grid.sh`, with or without this additional replay, scans all project proof modules for direct uses of Lean's admission constant and computes the transitive axiom dependencies of **every** theorem. It rejects new logical postulates and skipped theorems. The only local bodyless declarations it allows are internal, unsafe compiler declarations, such as lifted code. The replay omits unsafe and partial code. The theorem dependencies are still checked, including those of declarations omitted from the short transcript.

```sh
LRAT=1 PARALLEL=1 REPLAY=1 sh verify-grid.sh .verification/parallel
```

The repository includes a supplementary [check of the physical statement](lean/PhysicalClassification.lean) added after the source archive was built. Run it with Lean 4.19.0 from this directory after the parallel build above.

```sh
LEAN_PATH="$PWD/.verification/parallel" lean -j 1 -s 131072 -DwarningAsError=true lean/PhysicalClassification.lean
```

The predicate `physicalLanguage` asks for a positive width, a grid whose serialization is the given word, and a valid layer order. It makes no call to the decoder. The theorem `serialize_read` proves the converse to `Physical.round_trip` for every binary array of the correct length. The equality `physical_eq` holds on all words, so it also covers malformed lengths. The theorem `physical_classification` transfers NP-completeness and the equivalence with P = NP. The theorem `physical_reduction` supplies a physical grid on every input, including negative inputs, with the six designated labels per bit, fixed seams and invariant mountain counts along each row. Both axiom reports should list only `propext`, `Classical.choice` and `Quot.sound`.

To include the supplementary module in a fresh kernel replay of the whole proof, use the same build directory and a separate output directory for the additional module.

```sh
(
  set -eu
  mkdir .verification/combined
  cp lean/PhysicalClassification.lean .verification/combined/
  cd .verification/combined
  export LEAN_PATH="$PWD:$PWD/../parallel"
  lean -j 1 -s 131072 -DwarningAsError=true -o PhysicalClassification.olean PhysicalClassification.lean
  set -- $(awk '$1 == "import" {print $2}' ../parallel/GridHardnessAudit.lean)
  lean -j 1 -s 131072 --run ../parallel/KernelReplay.lean "$@" PhysicalClassification
)
```

On 16 December 2026, a clean Lean 4.19.0 build reproduced all 161 original proof modules byte for byte. The original replay checked 5,809 logical declarations including 3,811 theorems. With `PhysicalClassification` the replay checked 5,828 logical declarations including 3,829 theorems in 162 modules. Both runs used only the three standard axioms listed above. The driver checked 29 duplicate equation proofs for equality and skipped 5,209 nonlogical compiler declarations. The original 279-entry axiom transcript matched exactly. All 41 LRAT checks and 13 comparisons with the original recognizer passed. These counts concern the formal statements described here. The [scope of the written arguments](#polynomial-cost-and-scope) is unchanged.

The verification scripts accept an output directory and default to `.verification` or its `long` subdirectory. Use a new directory for a clean replay. They compile the proofs from the supplied sources. The large order proofs and finite placement checks can take substantial time. The run checks the axiom lists before any optional kernel replay. The standalone Python and C++ replays are independent of that run.

## Try the compiler

A formula is a JSON list of triples of signed nonzero integers. The Python front end requires at least one clause. It renumbers the absolute values that occur, including sparse names. Repetitions within a clause are permitted. The compiler numbers distinct absolute names in increasing order. The first command emits only labels. The second constructs and checks a full stack for the specified assignment.

```sh
printf '%s\n' '[[1,1,1],[-1,-1,-1]]' | python3 reduction/reduce_map.py
printf '%s\n' '[[1,-2,3],[-3,2,-1]]' | python3 reduction/reduce_map.py --true '[1,2,3]'
```

The word is read in row-major order, taking the edge to the right and then the edge below, skipping missing edges. Zero means mountain. The width is $(|w|+3)/5$. Stack entries are zero-based row-major cell numbers in bottom-to-top order. Use `--reserve` to allocate both signed tests for each variable. With identical indexing this is the indexed construction in [ProgramEncoding.lean](lean/ProgramEncoding.lean). Without it the compiler skips unused signs.

[The sparse Lean input](lean/SparseNames.lean) has a separate sign and an arbitrary natural number for each name, including zero. It allows an empty list of clauses. It uses $3\ell$ slots indexed by first occurrence, with any repeated slots left unused. This and the Python numbering preserve satisfiability. They need not give identical words or widths.

### Running the Lean reduction

After a default build, each input line below denotes a separate formula. Consecutive groups of three space-separated decimal names form clauses. A leading minus on a name denotes a negative literal, so `0` and `-0` use the two signs of name zero. A blank line represents the empty formula. The CLI reports syntax errors with exit status one. The binary mode below implements the total reduction of Proposition 10.1, including the six-column negative instance for malformed bit strings.

```sh
printf '1 -2 3\n1 1 1 -1 -1 -1\n' | LEAN_PATH="$PWD/.verification" lean --run .verification/CompileGrid.lean > maps.txt
```

[CompileGrid.lean](lean/CompileGrid.lean) writes the complete labels, one map per line. The first instance has width 15,996 and the second has width 58,334. [The implementation](lean/Tabulated.lean) stores lengths, coordinates and local arrow tables to avoid recomputing them for each bit. `Tabulated.compile_eq` proves equality with the entire array from `Source.compile`. The text interface is outside that theorem. [The differential check](reduction/check_grid.py) aligns the two naming conventions, compares all digits on four inputs and replays a complete stack on each of the three satisfiable cases. The examples include the empty list, opposite unit clauses and a name larger than $2^{128}$.

### Running the binary reduction

With `bits` the same driver accepts one bit string per line. The first zero terminates a header of $d$ ones. Each following record has one sign bit, with one for positive, then $d$ bits of a variable name in increasing order of significance. Records are grouped in threes. For example, `0` encodes the empty conjunction, `0101` encodes $(0,\neg 0,0)$ using zero name bits, and `110110001111` encodes $(1,\neg 2,3)$ with two name bits. Here zero denotes a variable, never a Boolean constant.

```sh
printf '%s\n' 0 0101 110110001111 111 | LEAN_PATH="$PWD/.verification" lean --run .verification/CompileGrid.lean bits > binary-maps.txt
```

The last line has no terminator. Every malformed binary word maps to `001010000111101000010000110`. It is the original six-column negative instance `Physical.fixture0`, refuted using its physical labels. The empty line is also malformed in this mode. Surrounding whitespace is stripped. Nonbinary characters within a line cause a text-interface error. [The parser](lean/BitParser.lean) is verified on every bit array. The driver checks 15 binary inputs, eight malformed, comparing 612,365 output digits with independently computed words or the specified negative instance.

### Converting a label word back to three-literal SAT

After a default build the following command emits one DIMACS file. The [Lean driver](lean/ExportSAT.lean) reads a single line, stripping surrounding whitespace. A nonbinary character inside the word counts as an invalid digit. Pass `batch` after the file name to process each input line separately.

```sh
printf '11\n' | LEAN_PATH="$PWD/.verification" lean --run .verification/ExportSAT.lean > example.cnf
```

For a well-formed word let $N=3n$ and $M=5n-3$. Variable $1+Ni+j$ means that cell $i$ precedes cell $j$. There are $N^2$ variables, including the diagonal, and $N^2+N^3+M+M^2$ clauses. The [reverse reduction](lean/ToThreeSAT.lean) uses the same list of signed triples as the forward reduction, with names starting at zero before DIMACS formatting. It repeats the last literal of short clauses. A malformed word gives two contradictory clauses on one variable. The proofs establish a bijection between satisfying assignments on the indicated range and valid orders for every well-formed input. This bijection concerns the encoding of a given map by a formula. The forward reduction can have several folds encoding the same truth assignment.

The [export check](reduction/check_export.py) reconstructs every clause independently from the physical labels, solves the exported formulas by branching and unit propagation, and checks every decoded order. Its 148 tests include the 13 historical counts, all 132 words of widths one and two, and the three malformed inputs in `reject_malformed`. For the small widths it enumerates all permutations independently and compares the exact sets of orders. The file format and I/O are tested separately from the Lean theorems.

### Reading a witness in Lean

Python writes the cell ID at each rank. [VerifyWitness.lean](lean/VerifyWitness.lean) takes the inverse permutation, one rank per cell in row-major order. Compute `ranks[stack[k]] = k` for every position $k$. For example, the one-column word `11` admits the stack `[1,2,0]`, so the second line to Lean is `2 0 1`. From the problem directory after a default Lean build, run

```sh
printf '11\n2 0 1\n' | LEAN_PATH="$PWD/.verification" lean --run .verification/VerifyWitness.lean
```

It prints `valid stack`. Sending `1 2 0` as ranks for that word fails. [The driver](reduction/check_compiler.py) also sends the inverse permutation for the width-112 example. The same ranks are tested against the negative word. Rejection of one attempted order is insufficient to establish nonfoldability. The negative proof below excludes every order.

For an edge between neighboring cells, the cell of even checkerboard parity must be lower on a mountain and higher on a valley. Horizontal adjacency uses the parity of the left physical column as page 0 or 1. Vertical adjacency uses the upper row as page 2 or 3. A certificate must be a permutation respecting all directions, with no two intervals alternating on any one page. In particular, a prescribed test in the intermediate strip is implemented entirely by labels on the final rectangular grid.

## What crosses the two seams

Each strip stamp gets a reflected or unreflected pass. At every interior guard, compare copies of one cell in all passes after returning to aligned coordinates. On an even aligned column the three row orders are $P$, its reverse, and $P$ again. The roles reverse on an odd column. The same $P$ works at every such guard. For instance, row A at aligned column 14 and row B at aligned column 7 both read $P$.

The proof establishes both inclusions. Every physical fold transmits a feasible strip order. Every such order can be lifted and read back. Thus one permutation has a short description, while deciding whether there is a feasible one is NP-hard. This statement allows succinct encodings whose feasibility test is expensive. Comparing passes $10i+1$ and $10i+7$ with the parity adjustment reads variable $i$. The assignments visible in folds are exactly the satisfying ones. There may be many folds per assignment.

For arbitrary grids the two orders on rows $A,B$ and $B,C$ must agree on $B$. Their only missing comparisons are the $n^2$ comparisons of $A$ with $C$. [The joint test](reduction/joint.py) checks the entire set of extensions by a Boolean formula. This gives a polynomial-size description. Deciding nonemptiness when the two orders are free is NP-complete. The proof leaves the complexity of extending two *prescribed* orders separate. It builds on the earlier [shuffle constraints](https://github.com/nazeeh111/open-mathematics/blob/29e88329f4cf081bf0cd31512d81098a1281c417/problems/09-map-folding/shuffle-constraints.md).

The preprint also treats decomposable negation normal form, or DNNF. Exact circuits can require exponential size for a linear number of comparisons even on a family with constant seam strings. The proof realizes vertex covers after conditioning some observed comparisons. These conditions are used in the circuit lower bound. The NP-completeness reduction supplies no conditions on the fold.

## Certificates and independent checks

| Check | Evidence |
| --- | --- |
| Local implications | [The window definitions](reduction/local.py) give 29 order problems. [The checker](reduction/check_proofs.py) verifies the origin of all 35,573 retained clauses, then checks 25,683 derived clauses using 194,038 references in [the proof data](reduction/proofs.gz). |
| Short ends | [The three head windows](reduction/corner_proofs.py) use 1,296 initial clauses, 974 derived clauses and 3,270 references in [the additional data](reduction/corner-proofs.gz). The two local suites together check 32 refutations. The nine physical refutations bring the total to 41. |
| Independent reconstruction | [A separate verifier](reduction/audit_print.py) reads the LaTeX tables and order words, rebuilds the windows, and replays the deductions without importing the compiler or the primary checker. |
| Direct physical orders | [The paired inputs](reduction/pair.json) have width 112 and 557 labels each. One includes its 336-cell stack. The other has a refutation using 2,715 initial clauses and 3,328 derived clauses, with 9,998 references. These premises use the physical labels and order axioms alone. |
| Earlier inputs | [The fixture driver](reduction/fixtures.py) includes the equal-moment pairs of [PR 11](https://github.com/nazeeh111/open-mathematics/pull/11). It replays all eight earlier negative cases and the width-112 negative from [the physical proof data](reduction/physical.gz). In the checkout it checks all 13 historical counts and the positive stacks using the earlier counter. |
| Constructive samples | [The verifier](reduction/verify.py) checks the five gate templates, both column triplings and exposed terminals, 1,512 satisfying one-clause and assignment pairs, and complete lifted maps in both compiler modes. |
| Exhaustive small strips | [The independent coordinate replay](reduction/stress.py) checks 219 feasible permutations through six stamps, 437 maps and 21,330 test occurrences. It decodes all interior guards. |
| Merge census | [The formula](reduction/joint.py) and [enumeration](strip_join.py) give identical sets of extensions through width four. At width four there are 6,432 merging and 32 failing pairs and 15,552 full orders. |
| Fixed seam patterns | [The switch checks](reduction/switches.py) replay all four compact one-variable settings and lift the four satisfying assignment and setting pairs. For two variables they check 4,096 masks, 879 satisfiable masks and 1,024 strip witnesses. |
| Agreement near the ends | [The end construction](reduction/ends.py) checks 3,276 template choices, the four supplied physical orders and two repaired full stacks per test map. Its five examples include a contradiction, a forced-variable conflict and three full solutions. |
| Bottom corners | [The corner tests](reduction/corners.py) check four head orders, three repairs, four full examples, and the validity of the cut index. They include two satisfying assignments and two contradictory inputs, one with a forced variable. |
| Minimality | [The nested construction](reduction/minimal.py) checks 3,276 choices of templates for the inserted strip, then the induced labels on the interior rectangle for all four truth combinations. It checks the proper rectangles when the inner formula is satisfiable and a full order when both are. |
| Vertex-cover readout | [The three-lane verifier](reduction/markers.py) tests every graph through five vertices. It checks every assignment at width 256 for eight vertices, including all nine choices of the two mark rows. |

### The strengthened theorem

The extra orders are supplied to certify promises. They place no restrictions on the sought solution. The first order respects every label. Removing a single designated row-C hinge from the crossing tests suffices, and every crossing of that hinge is with row A on page 1. Restricting this one order to the two adjacent row pairs gives two folds agreeing on all of row B. The second order is a fold after reversing precisely the three labels joining two consecutive columns. The last two orders agree on the entire intersection of their column intervals.

[The small examples](reduction/promises.py) exercise the construction with short runs. They do not satisfy the long-overlap promise. For example, the following command must reject the short run.

```sh
printf '%s\n' '[[1,1,1]]' | python3 reduction/promises.py --emit --gap 1 --require-power 2
```

For a fixed integer $k\ge 2$ the check is $B^k\le n$, where $B$ counts the columns outside the overlap. [The padding calculation](reduction/padding.py) selects the least positive odd run length satisfying this inequality. The physical checker uses the same integer test.

| Formula | Width | Overlap | Outside | Crossing pairs, all at one hinge |
| --- | ---: | ---: | ---: | ---: |
| $q\lor q\lor q$ | 24,206,690 | 24,201,770 | 4,920 | 271,986 |
| That clause and $\neg q\lor\neg q\lor\neg q$ | 97,891,440 | 97,881,546 | 9,894 | 822,618 |

For these $k=2$ cases [the streaming checker](reduction/long_replay.cpp) expands a three-pass seed. The run consists of copies of two alternating passes followed by the final pass with its own exit. In a slot, run copies are consecutive in forward or reverse order, with each tripled cell kept together. The checker verifies the three seed copies agree in aligned coordinates and that the two lists of overlap instructions are identical. It visits every cell of each expanded order. A bit set records membership and four stacks check edge directions and nesting. The extra bit on a stack entry records whether its edge opened inside the exceptional interval. This counts all its crossing partners and checks their rows. A mismatch in any of these checks aborts the replay.

The long replays verify the supplied orders. The negative conclusion for the second map follows from the reduction and the contradictory formula. A separate physical unsatisfiability certificate is provided for the much smaller 112-column pair.

### Fixed seams and the stronger overlap

For the ordered family in the paper, run

```sh
printf '%s\n' '[[1,1,1]]' | python3 reduction/switches.py --emit --ordered > word.txt
```

One variable already gives 815,842 columns. The list contains all ordered triples of signed names, including repetitions and tautologies. The default Python catalogue instead collapses permutations and removes tautologies. The constructor expects a nonempty list using the names 1 through $t$. In either version the catalogue fixes the entire background. The only variable positions are pairs of cuts on the odd longitudinal page. Each input bit exchanges one all-mountain cut with one all-valley cut. The all-zero setting folds.

For the combined promise of Corollary 7.3 the paper permits a convenient odd padding of $2B^k+1$. The examples use the least adequate odd length. Both choices leave all tests unchanged. The C++ program uses a marker bit in its stack indices and requires the width to be less than 715,827,882. Besides the two cases above, it verifies the width-24,206,690 negative unit clause with its variable left free and with its variable required true. These last two inputs differ in exactly six labels. The change preserves the supplied suffix fold.

[The repetition check](reduction/repetition.py) handles examples beyond this size without iterating over billions of cells. It expands the three-pass seed to nine passes, compares every list and digit to a direct construction, and checks the resulting orders by the four-page test. Each additional pair of passes can be deleted without affecting any failure on four other cells. The proof in the finite-verification section justifies this inference for arbitrary repetition counts. The script verifies the integer bounds at $k=2,3,5$ for the four settings of the compact pair of opposite unit clauses with selectors. For $k=2$ the resulting width is 4,291,036,632. This is a proof by deletion plus a finite check, distinct from a full expanded replay.

Theorem 8.1 achieves overlap $n-60$ without padding. Each of the two supplied folds omits only thirty columns at one end. Both display a comparison opposite to the one required of a full fold. The supplied common order cannot be extended even on positive instances. To generate a map with all certificates, run

```sh
printf '%s\n' '[[1,1,1],[-1,-1,-1]]' | python3 reduction/ends.py --emit > ends.json
```

The width is 14,190 and the overlap is 14,130. In the JSON files all cell IDs are those of the whole map. The interval `overlap` includes its first column and excludes its last. The field `cut` gives the index of the column on the right of the three reversed labels, one more than the cut index in the paper.

### Every input bit in exactly six places

Theorem 7.4 keeps the comparison tests of the ordinary formula layout. To force a bit on a designated variable the compiler uses one of two paths through ten stamps. They have opposite signs at edges 1 and 5 and a common backward edge at 3. The possible orders of this block can vary. In every order the signal of the wrong literal is above stamp 7.

The single comparison of Corollary 5.3 recovers assignments on ordinary maps. A designated variable needs a different rule when both signals lie above its threshold. Read its specified value even in that case. The function `projection.decode(formula, pins, order)` checks the strip order and applies this rule. A regression test lifts such an order for $(x_1\lor x_2\lor x_2)$ with $x_1=1$, checks all 27,876 physical cells, and recovers both variables as true. Applying the ordinary default to the first variable would incorrectly set it to false.

The [compiler for designated values](reduction/projection.py) accepts a list of nonzero signed triples and a partial assignment. This example imposes equality of the first two bits using a third variable.

```sh
printf '%s\n' '[[1,3,3],[-1,-3,-3],[2,3,3],[-2,-3,-3]]' |
    python3 reduction/projection.py --pins '{"1":0,"2":1}' > equal.map
python3 reduction/projection.py
python3 reduction/routing.py
```

The first command gives a negative instance of width 38,754. With both pins zero it folds. The default test checks the two positive stacks against the actual physical bits, compares the support of every change, and checks every two-by-two square on all four words. It also checks both orders against the table in the paper when the `--tex` option is used. There are nine orders consistent with each setting among all 14,060 noncrossing ten-stamp orders when stamp zero must be first. The script also tests 896 complete strip orders, including free and designated variables.

[The routing program](reduction/routing.py) implements Proposition 7.6. It tests every permutation on two, four and eight wires, the gate truth tables, and all 16,384 assignments to the two variables across 4,096 ordered formulas of two triples each. Exactly 4,092 formulas have a solution and the total number of satisfying assignments is 12,544. It constructs strip witnesses for settings at one, two, four and eight clauses. Their predicted widths, beginning at 6,064,424 columns, are computed without expanding the grids. Use `--instance` to send a signed formula on standard input and obtain the fixed clauses, settings and predicted width in JSON. The proof of the network size and the sparse time bound is in the paper.

### Two corners and minimal obstructions

Theorem 8.3 uses different heads for the end passes. The first supplied order respects every hinge. Its two crossings are the two longitudinal hinges at the bottom corners and the two transverse hinges at those corners. Deleting either corner gives a fold. The restrictions agree on $3n-2$ common cells. Reversing both labels at either corner or at both corners gives a full fold by moving only the affected cells. A separate order folds the bottom two rows. This theorem imposes no agreement requirement between that order and the supplied top two rows. Every proper contiguous subrectangle folds.

```sh
printf '%s\n' '[[1,1,1],[-1,-1,-1]]' | python3 reduction/corners.py --emit > corners.json
printf '%s\n' '[[[1,1,1]],[[1,1,1],[-1,-1,-1]]]' | python3 reduction/minimal.py --emit > minimal.txt
```

The first example has width 12,654. In `corners.json`, `order` gives the two-crossing stack, `lower` the bottom two rows with their original orientation, and `alternate` the fold after reversing the three hinges between `cut-1` and `cut`. The verifier reconstructs the other three orders by the corner moves. The second example has width 30,608 and is given by the label word alone. It is minimal because the inner formula is satisfiable and the outer one is contradictory. In Theorem 8.5 either definition of minimality is DP-complete. DP is the class of intersections of an NP language and a coNP language.

## Formal statements

The main results are [`ThreeRows.Bounded.Tableau.np_complete` and `polynomial_iff`](lean/MachineCompleteness.lean). The first proves membership and hardness with deterministic polynomial-time many-one transducers. The second proves equivalence between a deterministic polynomial-time decider for foldability and equality of the deterministic and nondeterministic classes, over all binary languages in the stated model. The predicates quantify over ordinary single-tape machines with finite control and alphabet. The proof requires no hardness hypothesis.

For an executable interface start with [`ThreeRows.Bounded.Bits.classification`](lean/BitComplexity.lean). Its statement quantifies over arbitrary binary inputs and certificates. It supplies one fixed reduction and verifier with polynomial cost bounds, identifies the output with the executable binary compiler and proves the equivalence in both directions. [`ThreeRows.uniform_classification`](lean/Classification.lean) gives the intermediate signed-triple and rank-array interfaces. The forward equivalence for arbitrary names is in [InputReduction.lean](lean/InputReduction.lean). The proof for indexed formulas is in [ThreeRowReduction.lean](lean/ThreeRowReduction.lean). The input [formula](lean/Decode.lean) has a variable index and a sign for each of three positions in every clause. Its satisfiability predicate quantifies over all Boolean assignments. The target predicate uses the unchanged [original stack model](lean/MapFolding.lean).

| Statement | Meaning |
| --- | --- |
| `Encoding.program_equivalence` | Satisfiability is equivalent to feasibility of the numbered, directed strip with its comparison tests. |
| `map_compiler` | Any strip program is feasible exactly when its three-row layout in pass coordinates has a legal order. The local placement and positive pair checks are discharged. |
| `Columns.static_equivalence` | The pass layout and the original physical order model agree for every program. [GridSegments.lean](lean/GridSegments.lean) accounts for every segment in both directions. |
| `seam_order`, `seam_image` | Every legal order transmits one permutation across the interior guards and the image consists of exactly the feasible orders. [SeamOrder.lean](lean/SeamOrder.lean) specifies the comparisons at every row and column. |
| `three_row_reduction`, `three_row_certificate` | For every formula, satisfiability is equivalent both to existence of an unrestricted `MapFolding.ValidStack` and to acceptance of a bounded rank certificate by the repository checker. |
| `explicit_reduction`, `explicit_size`, `quadratic_bits` | The same equivalence holds after serialization and decoding. The output has exactly $5n-3$ binary digits, at most $6300(t+\ell+1)^2$ for $t$ variables and $\ell$ clauses. |
| `Source.compile_iff`, `Source.quadratic`, `Source.reduction` | Arbitrarily named satisfiability is equivalent to foldability of the serialized word and to existence of a verified array of ranks. The word uses at most $6300(4\ell+1)^2$ bits. |
| `Witness.verify_iff`, `Witness.linear` | [The verifier](lean/WordCheck.lean) works on all label words, checks dimensions and alphabet, and requires $3n$ ranks below $3n$. Linearity refers to entries. Binary encoding uses $O(n\log(n+1))$ bits. |
| `Truth.assignment_image` | [Every guard readout](lean/AssignmentImage.lean) has exactly the satisfying assignments as its image. |
| `Joint.count`, `Joint.short`, `Joint.bijection` | [The clause count](lean/JointFormula.lean) and [the exact correspondence](lean/JointMerge.lean) hold for arbitrary widths and strip data. |
| `ToSAT.reverse_reduction`, `ToSAT.word_size`, `ToSAT.exact_image` | [Conversion back to signed triples](lean/ToThreeSAT.lean) has the exact clause count, bounded variable names and the assignment correspondence above. The equivalence covers malformed words as well. |
| `Selection.universal_iff`, `Selection.fixed_width` | [The fixed-seam compiler](lean/FixedSeams.lean) uses all ordered triples. Its word has at most $6300(t+4(2t)^3+1)^2$ bits. |
| `Selection.seams`, `Selection.exchange`, `Selection.differences` | [The precise physical cuts](lean/SelectedGrid.lean) are specified via pass boundaries. Only the selected pairs change. |
| `Selection.label_projection`, `Selection.injective_words` | [Each digit](lean/LabelProjection.lean) is constant, a mask bit or its negation. Different settings have distinct encodings. |
| `Marks.cover_image` | [The vertex-cover equivalence](lean/MarkerCovers.lean) uses actual folds of the fixed [uniform-seam assignment](lean/MarkerSheet.lean). Its [walk](lean/MarkerWalk.lean) uses the earlier [same-page theorem](lean/UniversalOrder.lean). |

The [height extension](lean/HeightReduction.lean) additionally proves the semantic reduction for every height $3+k$. [The row lemma](lean/RowExtension.lean) duplicates the last row and alternatingly orders the two copies in each column. [The bridge](lean/RectangleLink.lean) identifies the general four-side predicate at height three with the original model.

The [proof builder](lean/OrderTactic.lean) reads order traces and constructs applications of [elementary rules](lean/OrderProof.lean). The kernel checks the resulting terms. The [axiom audit](lean/GridHardnessAudit.lean) prints 279 selected dependency lists for the main theorems, the local negative proofs and the replayed physical fixtures, among other results. The [recorded output](lean/GridHardnessAxioms.txt) lists their dependencies. Its [checker](reduction/check_axioms.py) accepts only `propext`, `Classical.choice` and `Quot.sound`. There are no problem-specific axioms, admitted goals or trusted native evaluation steps. [CompileCases.lean](lean/CompileCases.lean) is an executable regression separate from the proofs. It agrees with the Python compiler on all constants, both physical words and three signed strip programs.

### From machines to physical grids and back

The proof of Proposition 10.2 starts with [a one-tape transition table](lean/ClockedMachine.lean). The head starts at zero. A left move there stays at zero. The machine reads one fresh binary choice per step and accepts according to the state at a fixed polynomial clock. The alphabet, input encoding, transition table, start state, accepting predicate and clock are fixed independently of the input. For the deterministic class, both choices have identical effects and the machine must be stationary in an unchanged state, making an unchanged write, by the clock.

* [The tableau](lean/ClockedMachine.lean) forces the initial head and symbols, the active transitions along the selected bits, the written cells and all the other cells that must be copied. Extra flags cannot hide the forced computation. [The converse](lean/RunAssignment.lean) assigns exactly the events in an accepting run. The pairing function and disjoint variable names are verified. [The bounded clause lists](lean/ClausePrograms.lean) include variable-length sublists, even empty ones. [One step](lean/TableauSteps.lean) and [all steps](lean/TableauProgram.lean) yield a uniform list of signed triples, followed by [composition with the physical map printer](lean/CompileClauses.lean).
* [The finite control](lean/MachineBlocks.lean) implements [tape scans](lean/MachineScans.lean) over [a fixed finite alphabet](lean/MachineTracks.lean). [Register operations](lean/MachineRegisters.lean) preserve unrelated tracks. [Polynomial bounds](lean/MachineBounds.lean) compose through [branches and loops](lean/MachineControl.lean). [Transfer](lean/MachineTransfer.lean), [temporary registers](lean/MachineValues.lean), [basic operations](lean/MachineTerms.lean), [accumulation](lean/MachineAccumulator.lean), [sums](lean/MachineSums.lean) and [arithmetic](lean/MachineArithmetic.lean) realize every expression on a one-tape machine. The bounds are for existence of polynomial-time machines. The simulated machines use unary work tracks and are unsuitable as practical implementations.
* [State and symbol numbering](lean/MachineCoding.lean) close a block into a clocked machine. [Writing a certificate](lean/MachineWitness.lean) uses a choice at each specified time. Every shorter word can be padded with zeros without changing any read. [The verifier theorem](lean/MachineVerifier.lean) gives a clocked machine for any fixed expression and polynomial bound on certificate length.
* For output, [the bit computation](lean/PrinterState.lean) first eliminates reads of the empty certificate. [The writer](lean/MachineWriting.lean) and [the printing loop](lean/PrinterLoop.lean) reuse that track. [The transducer](lean/MachineTransducer.lean) returns to zero and halts with the entire word followed by blanks. [Composition](lean/MachineChain.lean) allows a deterministic decider to start on the printed track. The clock includes the last write needed to place the simulated symbol on a previously untouched cell. [The concluding proof](lean/MachineCompleteness.lean) also proves that every word printed by the reduction is a well-formed grid.

### Formal verification of the projection

[Theorem `ThreeRows.Bounded.Tableau.six_occurrences`](lean/PinFamily.lean) is stated for every binary language decided by a polynomially clocked nondeterministic machine. It gives one polynomial-time deterministic transducer for all lengths together with the support of its physical assignments. For each length it supplies disjoint ordered pairs of odd cuts. The theorem identifies all six labels per bit, the two unchanged seams and the exact set of differences between any two words of that length. Its last equivalence uses `MapFolding.ValidStack`.

* [The two local orders](lean/PinnedWords.lean) and [the exclusion of the wrong signal](lean/PinnedForcing.lean) prove the new template facts. [Decoding](lean/PinnedDecode.lean) applies to arbitrary solutions. [The rank changes](lean/PinnedRanks.lean) and [the four consecutive ranks](lean/PinnedSpans.lean) give [the strip equivalence](lean/PinnedSolution.lean). [The physical cuts](lean/PinnedCuts.lean) and [the serialized map](lean/PinnedGrid.lean) give the arbitrary partial assignment theorem.
* [The length-dependent tableau](lean/LengthTableau.lean) uses variables with time indices beyond the actual computation as input bits. [The tautologies](lean/InputPorts.lean) reserve index $3i$ for bit $i$. [The uniform clause list](lean/LengthList.lean), [input access](lean/TableAccess.lean), [the formula for changed labels](lean/PinCorrection.lean) and [the printer](lean/PinPrinter.lean) connect the fixed shape to the transducer. The logarithmic workspace bound is a written argument.
* [The distance bound](lean/CutMinimum.lean) proves the three-to-one rule for all foldable maps and the six-label lower bound for all distinct maps obeying this rule with the same seams and the same mountain count in the first row. [The finite parity checks](lean/PieceParity.lean) cover all blocks. [The hinge proof](lean/HingeParity.lean) extends them across joins and [the grid theorem](lean/GridParity.lean) proves local admissibility on every output of the general compiler, including negative inputs. [The row counts](lean/RowWeight.lean) are equal in every setting of the projection at a given length. Together these show why the bound applies.

### Polynomial cost and scope

[The expression language](lean/BoundedCode.lean) has constants, indexed registers, read-only queries, arithmetic, comparisons, conditionals and bounded sums. A printer computes its length and then evaluates a digit expression at each index. The syntax has no general recursion, function-call instruction or input-dependent program text. Each subexpression contributes one plus its result, including both branches of a conditional. Sums also charge one per iteration. The printer charges one per digit. This bounds the number of arithmetic steps and the largest intermediate value, since a partial sum of natural numbers never exceeds the whole sum.

The theorem `Bounded.Code.polynomial` constructs the bound by recursion on syntax. It is a polynomial in the upper bound on all query answers and initial register values. The [composition rules](lean/BoundedOps.lean) and [bounded searches](lean/BoundedSearch.lean) give one expression over a whole family of inputs at a time. In particular a single expression must work for every input size.

* [Formula access](lean/FormulaTape.lean) returns the clause count, signs and results of equality tests on names. It never uses an identifier's magnitude as a bound. [Test membership](lean/BoundedIncidence.lean), [pass coordinates](lean/BoundedPlacement.lean) and [physical edge directions](lean/BoundedDirection.lean) give the [uniform printer](lean/UniformReduction.lean). Its cost is polynomial in $\ell+1$ in this model. The word it produces equals `Source.compile` on every input.
* [The numerical form of the verifier](lean/NumericWitness.lean) scans both segment families in physical coordinates. [The uniform verifier](lean/UniformVerifier.lean) reads lengths and entries of the label and rank arrays. It clips values above the range needed to detect errors. Its output agrees with `Witness.verify` for arbitrary arrays. The query answers are at most $2|w|+3$. The rank array for an accepted word has $3n$ entries, each less than $3n$.

[The bit interface](lean/BitRead.lean) implements the queries of both programs using just the input length and individual bits of the input or witness. [Name lookup](lean/BitNames.lean) and [the bounded expressions](lean/BitFormula.lean) recover sign, name equality and the clause count without constructing an integer of the name's magnitude. [The shape criterion](lean/BitParsing.lean), [syntax test](lean/BitSyntax.lean) and [language definitions](lean/BitLanguage.lean) prove unique decoding and cover every invalid bit string. [The binary verifier](lean/BitRanks.lean) computes each rank as the sum of one row in a square matrix of bits. Missing bits are zero and extra bits are ignored. The acceptance theorem needs at most $4|w|^2$ witness bits for a map word $w$. No hypothesis of correct formatting or uniqueness of the supplied ranks is required.

These are complexity bounds for the fixed expressions whose existence Lean proves. They are independent of the runtime of the Python implementations and of proof elaboration. Proposition 10.1 and the following subsection give the logarithmic workspace argument on paper. In the reduction, a query comparing two arbitrary binary names can rescan their digits with position counters. In the verification problem the witness can be restricted to ranks of logarithmic bit length. With fixed nesting, arithmetic on the polynomially bounded counters, input scans and sequential output take polynomial time in the total bit length. For arbitrary supplied certificates this includes the actual length of their encoding. The bit-access bounds count single-bit queries. The one-tape implementation above verifies polynomial time directly. The implementation's running time is separate from the proved cost for the fixed programs.

The proof in Section 2 uses the classical completeness of 3SAT. The separate machine proof supplies its own computation tableau. The correspondence with other standard machine conventions is a written argument. The closed-form width and cut indices of Section 7 follow by counting incidences on paper. The general construction of the additional certificates, the circuit counting argument and the conditional time bounds are also paper proofs. [OneHinge.lean](lean/OneHinge.lean) checks the extra 96-cell order and all its crossings. [EndWitness.lean](lean/EndWitness.lean) checks the endpoint calculation and agreement of the retained block cells. [The three head refutations](lean/CornerProofs.lean) and [the head orders](lean/CornerOrders.lean) prove the new finite claims, including all three repairs. [The insertion lemma](lean/Insertion.lean) proves the inner order with exposed extreme ranks for arbitrary nonempty banks. Substitution in the outer strip and the general minimality reduction are written proofs. The formalization starts from Morgan's static combinatorial criterion. It makes no assertion about continuous folding motions or simple-fold sequences.

## Status and prior work

The [source model](https://erikdemaine.org/theses/tmorgan.pdf#page=10) fixes the four physical sides, the checkerboard convention and the two conditions for a folded state. Morgan gives the two-row algorithm. [Eppstein's October 2026 slides, page 10](https://ics.uci.edu/~eppstein/pubs/ACM-UCI-2026.pdf#page=10) specifically identify three rows as open.

[Eppstein's parameterized algorithm](https://doi.org/10.2197/ipsjjip.33.954) uses both treewidth and ply. The arrangement graph for a map has two vertices, but the ply for three rows is $3n$. The circuit lower bound uses the graph CNF argument of [Bova, Capelli, Mengel and Slivovsky](https://arxiv.org/abs/1411.1995v3), with a self-contained proof for the needed graphs.

The search on 12 December 2026, repeated on 14 December, covered indexed papers, arXiv full text, issue and repository searches, and public proof discussions. [Formal Conjectures 2279](https://github.com/google-deepmind/formal-conjectures/issues/2279) was an open question with no posted proof. Its note about two rows is superseded by Morgan. [Issue 2280](https://github.com/google-deepmind/formal-conjectures/issues/2280) concerns enumeration. The [mapFolding repository](https://github.com/hunterhogan/mapFolding) also studies counting. The [Jia–Mitani order-extension method](https://doi.org/10.17654/0972555526022) and [Fofonov's periodic classification](https://arxiv.org/abs/2609.16776) concern two rows. [Jia and Zhao](https://doi.org/10.3233/ATDE220012) prescribe a partial overlapping order on a strip. The embedding results of [Akitaya et al.](https://arxiv.org/abs/1708.06730) and [Da Lozzo et al.](https://doi.org/10.4230/LIPIcs.SoCG.2026.36) allow more general graphs or page assignments.

The earlier [changing-page theorem](https://github.com/nazeeh111/open-mathematics/tree/29e88329f4cf081bf0cd31512d81098a1281c417/problems/09-map-folding/) and the seven incorporated problem branches give parameterized algorithms and obstructions to particular representations. [PR 11 at its reviewed revision](https://github.com/nazeeh111/open-mathematics/tree/270a9e4d373c2d18726849d722e69c6524a1ac21/problems/09-map-folding/) recovers counts from crossing moments under parameter bounds. Its two Python check suites were replayed separately. The new reduction enforces the chosen comparisons using only MV labels. The search found no prior proof of the same unrestricted classification. Concurrent and unindexed work cannot be excluded.
