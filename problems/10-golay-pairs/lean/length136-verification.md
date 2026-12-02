# Kernel replay at length 136

**Lean 4.19.0 checked all 18,854 unordered sign cases in both orders.** The 193 parity modules cover 18,496 cases, and 358 signed-character modules cover the remaining 358. An independent parser compared the numeral pairs in the checked sources with every line of the canonical table. [Run receipt](../certificates/136-kernel-receipt.json) · [All 551 checked modules and per-module hashes](../certificates/136-kernel-modules.tar.gz) · [Archive comparison](audit_lean136.py)

The [canonical length-136 sign table](../certificates/136-signs.tsv) contains 18,854 unordered pairs of agreement masks. Its SHA-256 is `8d828163824a8e28ef506714411998439420a500c34a90612f23da20f58f143a`. An agreement mask compares the two original binary rows. The other mask compares the first row with the reversal of the second. The conclusions in these modules quantify over all binary input rows with the indicated masks. [Swapping the masks](MajoritySigns.lean) follows by reversing one row, which preserves each ordinary autocorrelation.

## The ordinary parity test

Each selected positive lag contributes edges internal to each of the two disjoint parts of an agreement support. A zero signed sum requires exactly half the edges to have opposite ends. Modulo two this is an affine equation on the unknown sign bits. Its variable mask is the XOR of all edge endpoints. The constant is bit one of the edge count. If a combination of these equations gives the constant one with no variables, no signs exist.

[PackedParity.lean](PackedParity.lean) computes this affine row using bit intersections, shifts and population counts. To count bits of a 136-bit word, it splits the word into the five residue classes of positions modulo five. In one class the aligned binary digits are powers of 32, all congruent to one modulo 31. Each class has at most 28 digits, so its residue modulo 31 equals its ordinary population count. The kernel checks this arithmetic, identifies the result with the direct edge-list equation and transfers the contradiction to the original binary rows.

[ShortSigns136.lean](ShortSigns136.lean) is a standalone example using the original edge-list checker. It excludes the 307 canonical entries for which the supplied parity elimination produces at most three lags in one orientation. [The small generator](generate_signs136.py) reconstructs that module deterministically.

## The modulo-eight test

Write the original sign coordinate at position $i$ as $(-1)^{x_i}$. For a chosen lag, the row of ordinary parity equations describes affine relations among the $x_i$. A certificate expresses the difference $x_i+x_j$ (in the field of two elements) for each contributing edge as a constant plus a linear form with bit mask $m$. The proposed identity is verified by XORing original parity equations. Its product of signs is then $w(-1)^{m\cdot x}$, where $w$ is $+1$ or $-1$. The checker verifies that the edge list contains exactly all contributing edges of all selected lags.

For the resulting list of terms, put $T=\sum w$. The integer sum of the selected lag correlations is congruent to $T$ modulo eight for every assignment when:

1. The sum of weights of the masks containing bit $i$ is zero modulo four for every $i$.
2. The sum of weights of the masks containing both $i$ and $j$ is even for every $j<i$.

Indeed, including a sign bit changes the value by minus twice the signed sum of the terms containing that bit. Modulo four this latter sum is its total weight, because every two-bit overlap has even weight. Modulo two every signed sum is its total weight. Induction starting from the empty assignment proves the congruence. A certificate with $T$ nonzero modulo eight contradicts zero at every selected lag. [Walsh136.lean](Walsh136.lean) proves the signed-character congruence. [WalshMasks136.lean](WalshMasks136.lean) checks the lag rows, substitutions and list of edges and proves the exclusion from binary input predicates.

## Reproduction

Use the Lean toolchain and foundational build instructions in the [problem README](../README.md). The command below assumes that `MajoritySigns.olean` and its imports have already been built in this directory. Each generator reads the pinned table, creates finite proof modules in the specified work directory and invokes Lean on every generated source. `decide +kernel` performs kernel reduction. The only axiom dependencies of the final exclusions are `propext`, `Classical.choice` and `Quot.sound`.

~~~sh
export LEAN_PATH=.
for module in PackedParity Walsh136 WalshMasks136 Central136 Descent136 PeriodEight136 Flag136; do
  lean -j1 -s 65536 -DwarningAsError=true -o "$module.olean" "$module.lean" || exit 1
done
python3 replay_parity136.py ../.fold-run/all-parity136 --width 96 --jobs 4
python3 replay_mod8_136.py ../.fold-run/all-mod8-136-fast --jobs 4
python3 audit_lean136.py ../.fold-run/all-parity136 ../.fold-run/all-mod8-136-fast ../.fold-run/136-reviewed
~~~

The archived ordinary parity run used the original packed checker at revision [5f8005a5](https://github.com/nazeeh111/open-mathematics/commit/5f8005a5b24d57ee005224a69108a52f7a0cae36). The later build only appends a public name for the proved singleton-lag equality so that the signed-character checker can reuse it. The receipt pins both source versions.

Each completed driver writes `verified.json` pinning the table, generator, checker, generated modules and their axiom reports. The drivers externally partition the original table and establish that the collection of numerical mask pairs agrees with the archive. The kernel checks the actual sign exclusion for each generated mask pair. The C++ enumeration, its complete coverage by the factor reduction, and the cited length-68 exclusion lie outside these sign checks.

[Central136.lean](Central136.lean) proves the six-lag contradiction for both nonconstant central masks directly from the binary input predicates. Its transfer theorem applies at arbitrary length to a certificate excluding two independent signings on a common agreement support. The [separate odd-repetition calculation](odd-period-supports.md) classifies the parity of periodic agreement masks for arbitrarily many repeated blocks.

## The executable descent flag

[Flag136.lean](Flag136.lean) proves that the regular-mask lookup or exact low-128-bit periodicity test used by the search implies the existence of a binary Golay pair at length 68. This applies to agreement with either the ordinary or the reversed second row. [Descent136.lean](Descent136.lean) checks the compression map for each of the 12 regular masks. For every compressed lag it verifies the two ordered lists of original edges whose contributions give the new lag sum. [PeriodEight136.lean](PeriodEight136.lean) exhausts the possible period-eight bytes under the mirror rule. Six bytes are regular, and each of the other ten has a common-support sign contradiction. Together with the published nonexistence at 68, these results justify the descent exits. The Lean theorems construct the shorter pair and require no assumptions about existence at 68.
