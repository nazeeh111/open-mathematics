# Separate descent checker (by the author)

This checker, written by the author, computes the reachable states of a finite descent for the formula `ABCDADC.CDADCBA` in the binary word `h(f^ω(0))`, with

- `f = (01,23,4,21,0)`
- `h = (0000,1011,0011,1101,10)`

The search compares literal words in exact factor languages from the two-letter covers described in [Complete bounded factor tests](../factors/README.md). The cover loop terminates because every `f³(x)` contains at least two letters. To enumerate a decoded seam, it indexes complete images of all parent factors of feasible lengths. This differs from the Python search's recursive codeword parsing and factor closure. The checker also uses a different variable assignment order.

## Why finite closure proves avoidance

A state consists of a level and a set of partially substituted fragments. Binary-level fragments describe the factor language of `h(f^ω(0))`. Source-level fragments describe that of `f^ω(0)`. The remaining variables must share one nonempty substitution. Each fragment can occur at any position.

For each live variable, the checker considers every image shorter than the level's threshold and substitutes a fixed value in every copy of that variable. An actual occurrence survives this branch because every new literal run in an instantiated fragment is a factor of the corresponding word. A fully realized fragment can then be deleted.

When all image lengths are at least the threshold, the checker uses the verified boundary profiles for length-10 windows on the binary level and length-3 windows on the source level. A profile marks each codeword boundary at offsets from zero up to one less than the window length. The same output window has the same profile at every occurrence. Sliding these windows along a live image fixes the boundary positions that lie inside it. The first cut in the first window and the last cut in the final window give the same trim lengths and values in every copy. Those cuts leave a nonempty interior because their combined trim lengths are less than the threshold. The removed suffix is nonempty because the profile omits the offset equal to the window length. Distinct codewords give a unique parent letter at each interval between consecutive interior boundaries. Consequently the decoded interior is a common nonempty parent image for each live variable.

Each choice of trims produces literal seams between the decoded images. For an interior seam, the checker considers its complete decodings as factors of the source word. At an outer seam, it allows a partial-codeword padding to reach the beginning or end of the occurrence's containing codeword. Each choice induced by an actual occurrence is included in these searches. Trying additional feasible trims or seam decodings preserves this implication.

A chain induced by an occurrence strictly decreases the lexicographic triple consisting of the number of live variables, the level rank (1 for binary and 0 for source), and the sum of live image lengths. Freezing decreases the first measure. Desubstitution from binary decreases the level rank. At the source level, each live image loses a nonempty suffix and the morphism is nonerasing, so each parent image is strictly shorter. An occurrence would therefore induce a finite chain reaching an empty state, which means every fragment has been realized. If the worklist closes without the empty state, the infinite binary word avoids the formula.

## Reproduce

The context-pruned worklist closed after 770,181 states without reaching an empty state. The state export contains 45,352 binary-level and 724,829 source-level states. The sorted export has SHA-256 `48f3bf05503d001f958db7fd42af9201359c94a58905ef7a27c93132ec9ec282`. See [context.log](context.log) and the compressed [canonical certificate](context-states.txt.gz).

Run `./replay.sh` to verify the raw and compressed checksums in [SHA256SUMS](SHA256SUMS), compile the checker, run both controls, regenerate the full sorted state list, and compare it byte for byte with the archive. The positive control substitutes `AAA.AAA` for the target formula, which has an occurrence with `A = 0`. The state-limit control truncates the target search before the initial state is processed. Both controls must return nonzero and report their respective reasons.

```sh
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic verify.cpp -o /tmp/unsolved-descent-checker
/tmp/unsolved-descent-checker 10000000 /tmp/unsolved-descent-states.txt --context
shasum -a 256 /tmp/unsolved-descent-states.txt
```

The checker rejects a reachable empty state. An exhausted state limit prints `INCOMPLETE` and returns a nonzero exit code. A closed worklist prints `CLOSED` and can export every reachable state in sorted order for a digest comparison with the Python research search.

The optional `--context` mode additionally filters states using the first and last symbols of live images. At an internal literal seam, the concatenation of the preceding variable's last symbol, the seam, and the following variable's first symbol must be a factor. The outer seams have analogous one-sided constraints. The checker repeatedly removes each endpoint value that has no supporting endpoint value at the other side of its seam. Since all copies of a live variable share their endpoint symbols, an actual occurrence survives every removal. The context mode may therefore have a different reachable-state fingerprint while using the same descent implication.

The plain checker, run without `--context`, also closed. Its sorted export contained 8,603,060 states and had SHA-256 `22e4796ac78918dd8d284a554948dd2e01de7d0b46274e50494f8ef8ecba2ead`. See [independent.log](independent.log). The smaller certificate is the one included with this checker.
