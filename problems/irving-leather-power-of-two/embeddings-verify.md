# Verification of maximality under increasing injections

The [preprint](embeddings/paper.pdf) fixes the number of participants. Its order is by weak improvement for all women, equivalently weak worsening for all men. An increasing injection only has to preserve the direction of comparisons. A maximal order admits no such injection into another stable matching order on the same number of couples except an isomorphism.

At powers of two there are $n^{\Theta_\epsilon(n^2)}$ nonisomorphic maximal orders in the interval $[(1-\epsilon)I_n,I_n)$ for each fixed $0<\epsilon<1$, where $I_n$ is the Irving–Leather count. This estimate holds separately for complementary ranks and for orders which cannot be increasingly injected into **any** profile with full layers. The latter condition means that there is no such target for which a complete sequence of rotations splits into layers, each moving every man once. Arbitrary lengths of rotations are allowed in that target.

The explicit examples in the second class have 224 matchings at eight and 169,760 at sixteen. The asymptotic result and the examples obstruct a proposed way to prove an upper bound. None of them exceeds the conjectured maximum. They leave the unrestricted problem open.

## Tests on actual preferences

Run the [checker](order-tests.py) with Python 3.10 or newer, from the directory of this note. It uses only the standard library and the [earlier eight-couple rankings](saturated-control.txt). The transcript is [order-tests.txt](order-tests.txt).

~~~sh
set -eu
out=$(mktemp -d)
cp order-tests.py saturated-control.txt "$out/"
python3 "$out/order-tests.py" > "$out/all"
cmp order-tests.txt "$out/all"
~~~

The seed uses the labels in the paper. To recover the old lists replace the names of the men and women in the new lists, including the owners, by the first and second arrays in the first line of the transcript. The checker verifies all entries under these replacements. It constructs full rankings by recording each partnership on a line when it is formed and reversing the women's lists. Every list must be a permutation. Replacing the second row by repeated swaps of the first row fails that check.

For eight and sixteen, the program constructs two sets of assignments.

* The search on the rankings starts with every possible partner. On assigning a man it removes the assigned woman and every combination with this assignment which would create a blocking pair. Such a combination cannot occur in a stable completion. It branches on every surviving choice for a man with the fewest options. At every leaf it checks distinctness and tests the entire matching for blocking pairs by intersecting two sets of preferred pairs. At eight it also checks the result by filtering all 40,320 permutations.
* The search on events takes or skips the next swap. Once a man has skipped an event he cannot take a later one. This gives exactly the ideals, since comparisons are generated on the men's lines. Duplicate outputs fail the test. The two searches must give identical sets. The SHA-256 field is for the lexicographically sorted assignments concatenated as bytes, one byte per man, with names starting at zero.

Full antichains are enumerated independently by choosing an event covering the first remaining man and removing both men while excluding all events comparable with a previous choice. Deleting one member from each full antichain produces no repeated set. For each cover relation the program locates a full antichain containing the lower event, missing the upper event and with at most two members comparable with the upper event. There are 48 and 224 covers, with 17 and 1,369 full antichains respectively. A separate calculation by support reproduces the nine contributions to the count 169,760.

## Counting and construction checks

* At sixteen the test tries every set of disjoint trades in the paper, using both row classes. The 184 arrays are distinct. Both permutations and the successive swap condition are checked on every array. A separate count uses the exact subsets taken in the last layer, with the sums over all supersets computed by adding one bit at a time. The maximum is 195,472 and occurs once in this family. These are labeled arrays. The result does not say the 184 orders are nonisomorphic.
* Through 128 the test constructs the four-uniform hypergraphs, checks the degrees and linearity and recovers the disjoint trades of a greedy packing from the changed entries. At 32 and 64 it runs the nonlayered example in parallel with a companion containing a trade between rows 1 and 9. The companion may mix different groups of eight. The program checks all partnerships, the current antichains before each batch and the height. This tests the scheduling clarification made after independent review.
* At 4, 8 and 16 the finite-field test enumerates the spans of consecutive directions and checks every proper allowed set against the counts for independent directions in the specified coordinates. The arithmetic at 64 uses exact fractions, including the two decimal comparisons. The lower comparison at 65,536 is by integer powers.
* The tests are diagnostics. The asymptotic lower estimates use the [Pippenger–Spencer theorem](https://doi.org/10.1016/0097-3165(89)90074-5). The count with one unrestricted block uses [the earlier branching estimate](branching/paper.pdf) and its [verification record](branch-verify.md). These inputs and the arguments passing from labeled examples to isomorphism classes are used in the written proof.

## Lean 4

Use Lean 4.19.0 with mathlib v4.19.0 as in the [setup](lean/README.md). With the library directories on `LEAN_PATH`, in the same shell run

~~~sh
mkdir "$out/lean"
for f in IdealInjection CutRigidity SwapSeparation
do
    cp "lean/$f.lean" "$out/lean/"
    (
        cd "$out/lean"
        export LEAN_PATH=".:$LEAN_PATH"
        lean -j1 -s 65536 -DwarningAsError=true -o "$f.olean" "$f.lean"
    )
done
~~~

[IdealInjection](lean/IdealInjection.lean) proves that a monotone injection on ideals into a poset with at most as many underlying elements is induced by a bijection. Membership in an image ideal corresponds to membership under that bijection, which reflects the order. [CutRigidity](lean/CutRigidity.lean) proves preservation of the generating comparisons when each has the indicated antichain and the target forbids replacement of one member. [SwapSeparation](lean/SwapSeparation.lean) derives this prohibition from an abstract word of swaps. Its hypotheses specify the two actors, comparability on each line, transfer to the next use of a line and the exclusion of returns. The final theorem `IrvingLeather.Maximal.Word.rigid_target` gives an order isomorphism inducing the injection.

In a clean build the reported axiom lists use only `propext`, `Classical.choice` and `Quot.sound`. No admitted result, native oracle or new axiom occurs. As a negative control, a guard for an event compared with itself would require simultaneous membership and nonmembership in the cut. After proving its negation in Lean, rewriting the false assertion with that proof left the rejected goal `False`. The formal proof starts at orders of ideals and words, with the hypotheses stated above. It does not prove the rotation correspondence, verify the construction of all the examples or formalize the asymptotic counts.

## Checks and contributions

Two independent fresh-context Codex reviews considered the proof in separate parts. One checked the maps, the cut argument, the seed, the trade packing and the isomorphism count. The other checked the independent directions, the boundary counts, the scalar comparisons and the final substitutions. In particular the latter obtained 125,776, 109,894 and 110,221 ideals for the three choices of the free block $X_8,Z_8,Y_8$ and checked the complete rankings for two of those choices. At block size four equality can occur, so the strict estimate is only asserted for sufficiently large blocks. Both reviews used the stated external inputs. They are project checks and the preprint is unrefereed.

Nazeeh Abdul-Hadi selected the extremal problem, directed the investigation beyond eight towards all powers of two, and specified the standards for independent review, original-input tests and formal verification. OpenAI Codex developed the proofs and constructions, implemented the tests and Lean modules and prepared the manuscript. The [prior work record](prior-work.md) credits Johnson's earlier order-eight proof and the paper identifies the earlier example, the classical representation theorems and other inputs.
