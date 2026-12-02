# Degree-nine filter descent over the field of five

The numerical classification reports sixteen primitive degree-nine filters that admit positive binary words. Each has two field roots, $2$ and $3$. [Filter classification](../degree9-filters.md) · [Language data](../degree9-language-results.json) · [Filter list used by Lean](DegreeNine/Filters.lean)

The certificate generator reads the sixteen vectors from both numerical reports. It reconstructs the reachable degree-nine coefficient histories and the four length-20 signed blocks separately at each root. Reversing a block or word is never used in place of testing the ordinary terminal padding. Sixteen of the 32 cases have 311 nonsink states, eight have 525 and eight have 585. The generator checks the state totals and the full four-block sets against the language report. Changes in auxiliary labels in the JSON do not affect the projected filter, root and block data. [Generator](generate_degree_nine.py)

The direct Lean certificates use the [finite word decoder](BlockFilterCore.lean) and the [ordinary correlation block theorem](BlockFilterNorm.lean). There is a direct automaton and Gram check at root two for one representative of each of eight reciprocal pairs, plus an independent direct check at root three for the first two filters. The ten direct certificates contain 4,086 nonsink states in total. The first shard contains the two first filters at both roots. The other six shards each contain one root-two case. A signed interchange of the input rows transports the reciprocal partners. The correspondence is checked separately at both coordinate basis vectors at every coefficient delay. The second root for every filter follows by negating the second input row. The complete modular convolution, including its degree-nine trailing coefficients, is transported by this operation. Every ordinary autocorrelation is preserved. [Root sign theorem](DegreeNine/RootSwap.lean) · [Signed row interchange](DegreeNine/Reciprocal.lean)

The kernel-checked endpoint `DegreeNineLanguage.degree_nine_modular_descent` uses the original binary rows, their ordinary aperiodic complementarity, the raw list of filter coefficients, one of the two specified roots and the finite-field convolution equation. It gives $n=20\lfloor n/20\rfloor$ and exhibits a binary Golay pair at $\lfloor n/20\rfloor$. The kernel-checked corollary `DegreeNineLanguage.least_outside_excluded` excludes membership in these filter languages for a least positive outside-family length. The all-prime enumeration of primitive degree-nine filters, arbitrary exponent dilations and the converse construction remain external. The checked endpoints use `propext`, `Classical.choice` and `Quot.sound`. The finite coverage, reciprocal pairing and distinctness statements use no axioms. The receipt records all source and compiled-module digests, the independently regenerated finite data and the axiom output from importing the final module afresh. [Endpoint source](DegreeNineLanguage.lean) · [Verification receipt](degree-nine-receipt.json)

To regenerate and compile with the pinned Lean 4.19.0 toolchain, run from the problem's Lean directory after building `BlockFilterNorm.olean` and its imports. The generator is deterministic. The checker commands use one worker. The checked source closure starts with the existing modules listed below.

~~~sh
python3 generate_degree_nine.py
export LEAN_PATH=.
for module in Golay QuarticBlock FilterLanguage FilterDescent BlockFilterCore BlockFilterNorm; do
  lean -j1 -s 65536 -DwarningAsError=true -o "$module.olean" "$module.lean" || exit 1
done
for module in Filters RootSwap Reciprocal; do
  lean -j1 -s 65536 -DwarningAsError=true -o "DegreeNine/$module.olean" "DegreeNine/$module.lean" || exit 1
done
for i in $(seq 0 6); do
  lean -j1 -s 65536 -DwarningAsError=true -o "DegreeNine/Part$i.olean" "DegreeNine/Part$i.lean" || exit 1
done
lean -j1 -s 65536 -DwarningAsError=true -o DegreeNineLanguage.olean DegreeNineLanguage.lean
~~~
