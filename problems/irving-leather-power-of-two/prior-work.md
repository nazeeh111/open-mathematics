# Prior work and order-eight replay

## Update on December 20, 2026

The [paper on crossing layers](bridges/paper.pdf) extends Tohid Atashbar's Theorems 42 and 196 in [version 1.7](https://github.com/tatashbar/cost-of-a-missing-stable-pair/tree/fd49202220486f0ab53c4bd7c5f66478db7ed565), also available as [Hexagon revision 4](https://hexagonmath.org/pdf/2612.03118v4). For recursive histories, he proves the maximal and missing-pair counts and the three values above the latter under complete reach of the interior blocks and a middle layer of swaps. His Theorem 73 includes alternating cycles in the transfer at sixteen. Our proof allows each crossing event to meet the two halves in different sizes and the failure relation inside an interior block to be a partial matching. The [supplement](bridges-verify.md) identifies the earlier inputs, source license and new checks. The comparison proof spells out a needed strengthening of the scalar induction in Lemma 194 to arbitrary subsets. This is a conditional result at every power. The latest public upper-bound thread and the source repositories checked on December 20 did not yield a general proof or counterexample.

The [nested-window proof](windows/paper.pdf) gives $195472\le M(16)\le434560$. The new ingredients are the simultaneous cost inequalities for two nested sequences of links, their consequence for displaced windows, and the integer bounds for seven-event windows on a line of either side. The proof uses the earlier full-cut table and the two-sided window estimates in [Atashbar’s version 1.7](https://github.com/tatashbar/cost-of-a-missing-stable-pair/tree/fd49202220486f0ab53c4bd7c5f66478db7ed565). The [verification record](windows-verify.md) identifies the exact external inputs and distinguishes our use of his shortfall estimate from a counting issue in a separate justification of the 117-event reserve. All the new bounds have been checked within the project. The proof has not been externally refereed.

The [original problem](https://lefttosolve.com/p/IrvingLeather.irving_leather_pow_two) and [unrestricted upper-bound thread](https://lefttosolve.com/p/IrvingLeather.irving_leather_pow_two.R2.H2) still provide no resolution at powers of two from sixteen onward. A further search of arXiv, the [Hexagon preprint record](https://hexagonmath.org/2612.03118v3), public proof discussions and public repositories found no earlier proof of the nested-window estimates or resolution of the full conjecture. Priority beyond the sources checked remains uncertain. The pinned GitHub version of Atashbar’s paper and programs is the source for the dependencies here.

## Status on December 17, 2026

**Jamar Johnson has priority for the unrestricted value $M(8)=268$.** His [November 30 commit](https://github.com/alchemist2014/unrestricted-stable-matchings-8/commit/5bd97a45ebda6c7d1c560f885628dab826af0b6d) predates our [December 11 proof](https://github.com/nazeeh111/open-mathematics/commit/f57d4705fec0b5356a7711d3ab3165721904a86b). Our earlier searches missed his manuscript. The [December 2 revision](https://github.com/alchemist2014/unrestricted-stable-matchings-8/blob/ccd0dd7662cf3cedb30f20b439616438bd6debb3/proof.md) gives the precise theorem, reductions and checker links. The author also provides a [PDF](https://github.com/alchemist2014/unrestricted-stable-matchings-8/blob/ccd0dd7662cf3cedb30f20b439616438bd6debb3/paper.pdf) and identifies the [initial](https://doi.org/10.5281/zenodo.24682705) and [revised](https://doi.org/10.5281/zenodo.24759637) Zenodo versions. This audit uses his pinned GitHub source. Zenodo was inaccessible in the verification environment.

The finite question at eight is closed. The lower construction belongs to [Irving and Leather](https://doi.org/10.1137/0215048). Johnson treats all complete strict rankings. His bound does not require all pairs to occur, a Latin profile, or synchronized swaps. His Section 6 separately covers the [interval-schedule subgoal](https://lefttosolve.com/p/IrvingLeather.irving_leather_pow_two.R1.H3.R1.H1).

Our [marked-interval proof](marked-cut.md) and [proof using changes of cut](changes-verify.md) are alternative proofs. The second gives the six equality classes and a bound on every coefficient of the antichain polynomial expanded at one. Its numerical input uses only the local words on four couples and short polynomial comparisons. These contributions are separate from priority for the numerical maximum.

## What Johnson's calculation covers

The common reduction is to histories of cycles with no repeated partnership after a change. The rotation representation and the account of the normalization by [Ghorbani and Mnich](https://arxiv.org/abs/2611.06494) justify using only precedence on intersecting sets of men. Dropping other relations preserves every ideal of the original order. Each man has at most seven changes and every event requires at least two men. Thus at most 28 events and antichains of size at most four have to be considered. The reduction applies before any search restrictions.

* A four-element antichain is a cut into four swaps. Coordinatewise earlier and later choices on all lines give meet and join. Each join-irreducible step of this distributive lattice changes at least four men. Indeed the threshold of a coordinate in the ideal representation tests one join-irreducible, so the changing coordinates of each step are fixed. Incomparable steps have disjoint changing sets. All steps incomparable with one specified step therefore use its complementary four men and form a chain. They can run consecutively, starting and ending with cuts on those four men. With their first pending swap each man has at most three swaps in a four-partner pool. Hence at most two steps can be incomparable to the specified step. With $h$ steps on a maximal chain, the lattice has at most $1+2h$ elements, by counting antichains in its join-irreducibles. If there are more than 17 cuts, there must be nine successive steps.
* In the [nine-step search](https://github.com/alchemist2014/unrestricted-stable-matchings-8/blob/ccd0dd7662cf3cedb30f20b439616438bd6debb3/checkers/frontiers.cpp), relabel at the first cut and choose the first changed group as an initial segment. The pending partners are already reserved. New pairings are generated by matching the least unmatched man to every remaining man. A cycle uses every ordering after its least element, including both orientations when distinct. Changing four men at each of nine steps and executing eight final incidences leaves $56-36-8=12$ incidences for all extra costs, including the prefix and suffix. Reconstructing one end backwards and the other forwards with shared encounter masks checks unseen edges across the entire word. Disjoint adjacent changes commute. A least sequence of changed masks cannot contain a smaller mask able to commute past a larger one. This cannot invalidate the first normalization since the initial four-mask is least and a larger initial group meets every subsequent one. The last-event calculation counts each incomparable tuple once.
* With at most 17 cuts, the windows in [Section 4](https://github.com/alchemist2014/unrestricted-stable-matchings-8/blob/ccd0dd7662cf3cedb30f20b439616438bd6debb3/proof.md) count each antichain together with one man's interval of common incomparable events. A $k$-antichain leaves at most $8-2k$ lines available. A window of length $l$ requires $l+1$ women in its convex hull, so $l\le7-2k$. Each $(k+1)$-antichain supplies at least $2(k+1)$ incidences by marking a participant of a deleted event. The interval lengths count these incidences. A central window and its one-slot extensions have joint signatures on at most five or six couples. The left extension restricts the link to an ideal, the right one to a filter. When both extensions are real, the two additionally excluded women are distinct by no return. Empty extensions can use distinct omitted labels as well.
* The five- and six-person searches start at identity and build cycles on unused edges. Relabel a word simultaneously on both sides and commute disjoint cycles. A lexicographically least representative survives both the prefix stabilizer test and the test for a smaller mask crossing a disjoint suffix. Truncating the six-person calculation at total excess six is justified only for the longer case, since $56-2r\le6$ for $r\ge25$. Each complete signed linear form on one joint signature is maximized before summing over the eight marked men.

## Separate integer calculation

[The local checker](johnson-check.py) reads data from the pinned checkout. It also reads the two explicit sets of [strict rankings and 268 matchings](schedules/best.json), checks every bijection against the blocking-pair definition and compares the full list, including distinctness and all 64 pairs. It uses no code from the external checker. There is also a [Lean proof for that profile](lean/EightCertificate.lean).

The multiplier denominator 3,312 clears both certificates. In each calculation all four antichain coefficients are 3,312 and the minimum coefficient among the 50 interval variables is zero. The global column includes the empty antichain. The values are recorded in [johnson-check.txt](johnson-check.txt).

| Event limit | Global numerator | Local numerator | Upper bound |
|---:|---:|---:|---:|
| 24 | 616,032 | 271,584 | 268 |
| 28 with excess at most six | 652,320 | 218,912 | 54,452 / 207 |

The integer parts are 268 and 263. The independent calculation checks the numerical certificates. Their application to all histories also uses the proof and the coverage of the searches.

Run the following commands in this directory with assertions enabled, Python 3.10 or later and C++17. Set `outside` to a new temporary directory. The first part reads the signed tables. Johnson's full replay rebuilds their inputs and runs all three nine-step cases.

~~~sh
set -eu
outside=$(mktemp -d)
git clone https://github.com/alchemist2014/unrestricted-stable-matchings-8.git "$outside/johnson"
git -C "$outside/johnson" checkout --detach ccd0dd7662cf3cedb30f20b439616438bd6debb3
python3 -I johnson-check.py "$outside/johnson" > "$outside/independent.txt"
cmp johnson-check.txt "$outside/independent.txt"
cd "$outside/johnson"
python3 -I checkers/certificate.py
python3 -I checkers/schedule_audit.py
sh checkers/verify.sh
~~~

Johnson's [verification record](https://github.com/alchemist2014/unrestricted-stable-matchings-8/blob/ccd0dd7662cf3cedb30f20b439616438bd6debb3/verification.md) lists the second implementation of both searches. The [original data and programs](https://github.com/alchemist2014/unrestricted-stable-matchings-8/tree/ccd0dd7662cf3cedb30f20b439616438bd6debb3) are his project's work under CC BY 4.0. The review here does not constitute peer review or an unrestricted Lean proof. Nazeeh Abdul-Hadi directed the investigation and required a prior-work check and certificate replay. OpenAI Codex located the earlier proof through Atashbar's references, reviewed the reduction, prepared this account and wrote the additional checker.

## Full replay of the two implementations

Both of Johnson's nine-step searches were run on the pinned December 2 revision. Their different paths through symmetries produced the following totals. The two programs agreed on the maximum in every case. Paths can repeat a history.

| First changing set | Primary paths | Second program paths | Maximum |
|---:|---:|---:|---:|
| 4 | 24,676,032 | 52,592,420 | 268 |
| 6 | 423,456 | 118,600 | 250 |
| 8 | 3,834,048 | 1,025,412 | 268 |

I rebuilt both signature tables using the cycle generator and the separate height-layer generator. The latter processed 34,304 histories up to symmetry on five couples and 259,681,708 on six with excess at most six. The resulting 1,893 and 146,546 distinct rows agree exactly. The raw five-couple output from the cycle program contains one trailing space per line, so a direct byte comparison fails. Removing only trailing spaces gave the published data byte for byte. The six-couple file needed no such change. The two normalized SHA-256 values are as follows.

~~~text
b9510de365abfbf3f0e5c99f0717f590d5a37f9687244377acf25c97b1f03409  five.txt
d93e50ced93c39fade7f9879519d5f8e4d5caecd728a2ba63db2d3d7aa2f913c  six.txt
~~~

[Johnson's reproduction commands](https://github.com/alchemist2014/unrestricted-stable-matchings-8/blob/ccd0dd7662cf3cedb30f20b439616438bd6debb3/verification.md) give the separate checks. The external certificate program and our integer checker each gave the two bounds above on the regenerated tables. His schedule program reproduced 14 reduced schedules on three couples and 2,366 on four, including 507 with simultaneous cycles. The independent blocking-pair count matched the full supplied set of 268 assignments. This combines a replay of his computations with a separate calculation of the certificate sums.

## Subsequent work and remaining scope

Tohid Atashbar, [*The Cost of a Missing Stable Pair*, version 1.3](https://github.com/tatashbar/cost-of-a-missing-stable-pair/tree/09cdbffff201fe9959c7af30f0f8e4e099321213) ([version DOI](https://doi.org/10.5281/zenodo.25317374)), reports a sharp 248 with a missing pair at eight and that the only counts above 248 are 250, 254 and 268. At sixteen he reports a bound of 476,139 for arbitrary strict preferences and the sharp 195,472 for histories with a full crossing by swaps between two otherwise independent groups of eight, without endpoint conditions on their four component histories. This makes a separate unweighted proof of that special case unnecessary. His bound of $2.586559^n$ uses [our meeting-time method](delay/paper.pdf) with new estimates for early arrivals. The [initial-swap method](branching/paper.pdf) gives $2.575^n$ and a weaker finite estimate at sixteen.

### December 19 update

[Version 1.7 of Atashbar's preprint](https://github.com/tatashbar/cost-of-a-missing-stable-pair/tree/fd49202220486f0ab53c4bd7c5f66478db7ed565) ([version DOI](https://doi.org/10.5281/zenodo.25362882)) supersedes the preceding figures. It reports $M(n)<2.475842407^n$ using initial-swap branching together with stronger local estimates, and $M(16)\le445{,}299$ in Theorem 62. Theorem 3 and Corollary 35 include the sharp upper bound 195,472 for histories in which there are two classes of eight and every person's partners change class once, with all initial couples internal. In particular they cover staggered exchanges between two previously completed halves, which the project had been investigating. A saturated history minimizing total support has this form by the [binary classification](prefixes/paper.pdf). This conclusion requires the support condition. A general saturated history need not minimize support.

The order-eight check of his Appendix A reproduced all 57 rows of cost, maximum, states and transitions. It gave 248 through cost 55 and 268 at 56. A macOS format warning on the diagnostic counter prompted a second run changing %lu to %llu for the platform's uint64_t type. The results agreed exactly. I also reproduced the rational and integral tables supporting the older bounds of version 1.3, including the five sets of 24,136 insertion inequalities, the ten-label calculation on 87,682,697 words with 197,889,000 split branches, the caps for pairs and triples, the gate estimates and the separate calculation at 56 gates. The searches for both order-eight results have distinct implementations. Replaying arithmetic does not by itself justify every combinatorial reduction.

The [formal conjecture](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/Paper/IrvingLeatherStableMatchings.lean), [public reduction](https://github.com/lefttosolve2/open-math-agents/pull/18320), [lower-bound proof](https://github.com/lefttosolve2/open-math-agents/pull/19547) and [upper-bound discussion](https://lefttosolve.com/p/IrvingLeather.irving_leather_pow_two.R2.H2) distinguish attainment from the general maximum. The [order-ten counterexample](https://lefttosolve.com/p/oeis-a357271) is outside the powers of two. The [assertion through exponent four](https://qedmarket.com/problems/1135?comment=9f94604f-d540-4e27-8be6-08b311ee1313) offered no proof of the unrestricted upper bound at sixteen that we could verify. Searches found no resolution for all powers of two. This is a scoped status report.

### Bounds, archives and priority at sixteen

The [full-cut proof at sixteen](gates/paper.pdf) gives an unrestricted upper bound of 440,937, using the computer-assisted estimates of [Atashbar, version 1.7](https://github.com/tatashbar/cost-of-a-missing-stable-pair/tree/fd49202220486f0ab53c4bd7c5f66478db7ed565). The discussion following his Theorem 62 reports 442,016 from his unpublished drafts. Following Theorem 69 he reports the largest and second largest numbers of eight-event antichains as 1,713 and 1,663. We credit these announcements. Our argument derives the value 1,713 and more detailed bounds by chain length. It leaves the second largest count undecided. Our bound for triples at 119 events uses the two missing edges in the designated graph to recover contributions from Atashbar's certificate.

The [replay](gates-verify.md) documents which external calculations were rerun. The four retained-link checks, three related calculations on eight-event cuts, four pair and triple checks at order sixteen, and two checks for the all-order paper reproduced the thirteen stored result files line by line. At 119 events, Atashbar's listing paragraph describes the case where the excess budget is used up. The generator and the verifier also include both smaller values, which are necessary. We rely on the cited paper's combinatorial derivations. The separate [width result](width/paper.pdf) improves the proportional threshold $n/6$ there to $n/5$ and gives a stronger loss in count. The [Lean proof from strict rankings](lean/ProfileUpper.lean) of the unrestricted $2.905^n$ estimate is numerically weaker than the bound in that paper.

The [main discussion](https://lefttosolve.com/p/IrvingLeather.irving_leather_pow_two) and its [upper-bound step](https://lefttosolve.com/p/IrvingLeather.irving_leather_pow_two.R2.H2) still showed no proof of the missing upper inequality on December 19. The [formal proof here](lean/BinaryProfile.lean) counts every stable assignment of one complete strict example at every power of two. It establishes attainment, which was already known. See [the earlier formalization and scope](lean/README.md#the-lower-bound-at-every-power-of-two).

## Manuscript checks

The December 17 reference revision of the ten manuscripts includes Johnson's work. The papers on changes of cut, weighted antichains and branching also discuss Atashbar's relevant results. [The checksums](revised-papers.txt) identify each LaTeX source, PDF and submission archive. Each archive contains one self-contained `paper.tex`. Under TeX Live 2026 with `SOURCE_DATE_EPOCH=1797483600` and `FORCE_SOURCE_DATE=1`, three pdfLaTeX passes with shell escape disabled in each of two new extraction directories produced identical PDF bytes per paper. The twenty final logs were free of warnings and box defects. The page review covered 169 pages. Every changed rendering was inspected, with unchanged pages matched by PNG hashes to the previously reviewed renderings. There has been no arXiv submission by this project.


The [December 19 rebuild](builds-dec19.txt) verifies that the eleven submission archives each contain exactly the current source and compile twice to the deposited PDF. It incorporates the intervening attribution edits in five manuscripts, including the reference to the restricted computation reported by mengxiaoz in the paper on even cycles. Direct access to the board API returned HTTP 403 on December 19. That reported count is not a premise of either proof about full layers. All five corrected archives have two clean final logs. All changed pages were reviewed visually and the other renderings were compared with those already reviewed.
