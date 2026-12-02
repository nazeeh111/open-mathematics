# Kernel replay for length-146 sign candidates

The complete length-146 replay checked 144 ordered archive rows. There were 72 unordered selector pairs. Seventy have a parity contradiction, and two require the modulus-eight character check. The kernel accepted `SignedArchive146.excludes_every_archived_row` using `propext`, `Classical.choice` and `Quot.sound`. The archive contains the 72 case modules, their axiom reports, the exact input and the aggregate proof. [Final certificate](../certificates/146-kernel-modules.tar.gz) · [Kernel receipt](../certificates/146-kernel-receipt.json) · [Input selector table](../certificates/146-selectors.tsv) · [Orbit enumeration receipt](../certificates/146-run.json)

The numerical search records the decimal fold seed, both hexadecimal normalized agreement masks and the sign-test status as four tab-separated columns. The [replay driver](../lean/replay_odd_signs.py) reads this ordered format and checks the seed, mirror condition and full ordinary selector equation. Each generated theorem rules out both orders for arbitrary binary input rows of the specified length.

[GenericPacked.lean](../lean/GenericPacked.lean) proves ordinary parity rejection for any length greater than one. The arithmetic implementation counts clipped masks of at most 150 bits using five residue classes modulo five and reduction modulo 31. Wider masks use a direct proved bit count. [GenericWalsh.lean](../lean/GenericWalsh.lean) checks substitutions from the parity equations and a signed sum of ordinary lag correlations that is nonzero modulo eight for every choice of signs. Its soundness theorem also accepts arbitrary length greater than one. It reuses the [length-independent signed-character congruence](../lean/Walsh136.lean).

When a table entry passes both necessary tests, the driver branches on free sign coordinates in the verified affine representation. A tree leaf supplies a lag and the range of values of the undecided sign products. A strictly positive or strictly negative range proves that lag cannot vanish. Every branch checks both values of its sign bit. Once all relevant signs are determined, a surviving assignment reconstructs binary rows whose aperiodic autocorrelations are checked at every lag. [Exact decision-tree soundness](../lean/ExactCharacterTree.lean) · [Binary witness and finite semigroup checks](../lean/BinaryWitness.lean)

The [separate length-26 fallback test](tree-controls-26.tsv) contains one excluded selector pair, which requires a branching certificate in this replay, and one realized selector pair. The latter reconstructs two binary rows at the known length 26. Lean checked the actual rows and every ordinary lag. At length 146 a positive witness check would imply the project's unrestricted existential statement, via `BinaryWitness.at146`. This implication has been proved; the length-26 control supplies the positive example. [Generated tree and positive control](tree-controls/)

The [six-row bounded control table](sign-controls.tsv) contains both orders of three ordinary polynomial survivors. The two unordered pairs at index 13,193,539,758 are rejected modulo eight. The third pair, at representative index 27,007,980,419, is rejected by ordinary parity. It was obtained by applying the arbitrary-width reference to the fold with seed 68,585,258,495. For each pair the Lean 4.19.0 kernel checked the actual exclusion theorem; the printed dependencies are ordinary Lean foundations. [Generated control modules and receipt](sign-controls/)

From the existing problem `lean` directory, first build `MajoritySigns.olean`, `Walsh136.olean` and their dependencies using the problem's [Lean instructions](../lean/length136-verification.md). Run the following commands.

~~~sh
export LEAN_PATH=.
lean -j1 -s 65536 -DwarningAsError=true -o GenericPacked.olean GenericPacked.lean
lean -j1 -s 65536 -DwarningAsError=true -o GenericWalsh.olean GenericWalsh.lean
lean -j1 -s 65536 -DwarningAsError=true -o ExactCharacterTree.olean ExactCharacterTree.lean
lean -j1 -s 65536 -DwarningAsError=true -o BinaryWitness.olean BinaryWitness.lean
lean -j1 -s 65536 -DwarningAsError=true -o OddSignArchive.olean OddSignArchive.lean
python3 replay_odd_signs.py 146 ../length146/sign-controls.tsv ../length146/.run/replay-controls --jobs 2
python3 replay_odd_signs.py 26 ../length146/tree-controls-26.tsv ../length146/.run/tree-replay --force-exact --jobs 2
~~~

To check a completed production table, feed the coordinator's actual result directory. The additional option checks its full-universe flag, endpoint and ordered-row totals. A separately copied table can supply the matching coordinator receipt using `--receipt`.

~~~sh
python3 replay_odd_signs.py 146 ../length146/.run/full/selectors.tsv ../length146/.run/kernel-full --require-complete --jobs 4
~~~

For each wholly negative input, the driver builds `ArchiveChecked.lean`. Its `include_str` input is the original TSV. The kernel parses its four columns and verifies that its ordered sequence of mask pairs is exactly the list of checked proof objects, including multiplicities. The resulting theorem `SignedArchive146.excludes_every_archived_row` rules out the original binary rows for every parsed entry. [Parser and archive theorem](../lean/OddSignArchive.lean)

The driver also verifies the numeral pairs in the generated case statements and pins the proof source, imported modules, compiled objects and axiom reports. It accepts both CPU and Metal coverage receipts. The GPU receipt gives the audited orbit count even when a partial snapshot has disjoint intervals. A successful positive report contains the two verified row masks. A certificate rejected by Lean makes the command exit nonzero. Previous completed receipts are retained under their content hashes during a new replay. A complete sign replay applies to the rows in its input; the search's CRT indexing and exhaustive numerical coverage have their separate [evidence and audit](review146.md).

The [packet builder](../lean/pack_odd_signs.py) checks the source, compiled-object and axiom-log digests against the completed replay, then packages the exact TSV, Lean sources, logs and report reproducibly. To make the final archive from the Lean directory, run `python3 pack_odd_signs.py ../length146/.run/kernel-full ../certificates/146-kernel-modules.tar.gz --require-complete`. For a bounded control run, omit the final option; its receipt retains the input coverage status.

The input-side argument is formalized separately. From a binary complementary pair of any length greater than one, negating one row if needed and interchanging the rows yields a pair with both selector constants equal to one. For twice an odd half-length, Lean derives the complete coefficient identity of the two bounded masks. At length 146, `PackedOddIdentity.candidate146` gives precisely the ordinary carryless product equation used in the sign table and the two palindromic 73-bit folds with central bit one. [Normalization and mirror proof](../lean/NormalizedOddSelectors.lean) · [Integer product identity](../lean/PackedOddIdentity.lean)
