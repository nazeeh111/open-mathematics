# Statement and source check

The target has a universal quantifier over finite simple **3-regular** source graphs and all finite nonnegative real symmetric interactions with positive index one. Taking sixth powers removes all roots, including the need to divide by a vertex count. For a nonempty source the equivalent formulation maximizes the partition function per vertex in the sense of the geometric mean.

## Sources checked on 20 December 2026

| Work | Relevant scope |
| --- | --- |
| [A. Sah, M. Sawhney, D. Stoner and Y. Zhao, A reverse Sidorenko inequality, v3](https://arxiv.org/pdf/1809.09462v3), [journal record](https://dspace.mit.edu/entities/publication/da8a59a8-a67c-4673-bc1d-d9fd55e4790e) | Conjecture 1.16 concerns the degree-dependent product. Theorem 1.12 covers triangle-free sources, with arbitrary nonnegative edge kernels. Corollary 1.15 includes the two-spin case. Lemma 3.3 supplies the path estimate reproduced for finite measures in Section 4. |
| [J. Lee, J. Oh and J. Seo, Counting homomorphisms in antiferromagnetic graphs via Lorentzian polynomials, v2](https://arxiv.org/pdf/2506.13659v2) | Conjecture 1.5 states the regular problem. Theorem 1.6 proves a double-cover comparison for clique blow-ups of bipartite graphs, in particular complete source graphs. A triangular prism has no two adjacent vertices with identical closed neighbourhoods and is nonbipartite, so that family does not cover even this cubic example. |
| [J. Lee and J. Seo, Antiferromagnetic models are clique-minimizing, v1](https://arxiv.org/pdf/2608.17920v1) | Theorem 1.1 is a lower bound using cliques. Section 1.2 distinguishes the proposed upper bound. |
| [M. Kripner, V. Rozhoň, R. Šámal, M. Šindelář and A. Zámečník, A six-spin obstruction to antiferromagnetic biclique maximization, v1](https://hexagonmath.org/pdf/2610.00241v1) | Theorem 2.1, Lemma 3.2 and Section 5 give the counterexample, its signed expansion and the two-coincident-laws observation. The source has degree sequence $(2,3,4,1,1,1)$. The paper explicitly leaves regular graphs open. |
| [E. Davies, M. Jenssen, W. Perkins and B. Roberts, Tight bounds on the coefficients of partition functions via stability, v2](https://arxiv.org/pdf/1704.07784v2#page=21) | Proposition 23 proves stability in sampling distance for the cubic antiferromagnetic Potts model. Theorem 1.2 here treats every interaction in the question of rank greater than one, via the joint spin law on one side of the biclique. |

A supplementary check on 21 December verified [H. Hatami, Graph norms and Sidorenko’s conjecture, v1](https://arxiv.org/pdf/0806.0047v1). Theorems 2.8, 2.9(iii) and 2.14 imply the Sidorenko lower bound on the cube. Section 5.4 gives a direct Cauchy–Schwarz calculation with a four-cycle term for the converse in Theorem 1.3. The supplementary search for quantitative cubic stability did not locate the uniform result above.

The literature and public-proof searches included combinations of “antiferromagnetic”, “one positive eigenvalue”, “biclique-maximizing”, “Sah Sawhney Stoner Zhao”, “cubic”, “3-regular”, “homomorphism maxima”, “bipartite double cover”, “six-spin obstruction” and both conjecture numbers. The [regular problem record](https://mathdb.com/p/w99d36f9ef4c/sah-sawhney-stoner-zhao-conjecture-on-antiferromagnetic-homo) and the [general problem record](https://mathdb.com/p/hb590d2255cc/antiferromagnetic-biclique-maximizing-conjecture) were leads. The mathematical comparisons above are based on the primary sources.

## Repository search

The [28 branch tips](checks/branch-tips.txt) are the heads inspected in the initial search of [open-mathematics](https://github.com/nazeeh111/open-mathematics). The search deduplicated blobs by Git object ID, including changes on non-default branches. It checked paths, 11,337 text and source blobs and extracted text from 292 PDFs. Terms included the above phrases, spelling variants, the paper identifiers, graph partition functions and reverse Sidorenko inequalities. The three text hits for bipartite double covers concerned slope number and star chromatic index. The scan did not index the contents of 203 large blobs excluded by the 3,500,000-byte Git filter, largely certificates and data. Their paths were screened separately.

The [resumable scan](checks/scan_tips.py) and [matching output](checks/scan_tips.txt) record the checked search terms, object counts and candidate paths. Run the following from the problem directory with Git, Python 3.11 or later and Poppler’s pdftotext. Point the scanner to a local clone containing the listed commits, trees and blobs below the size limit.

```sh
python3 -B checks/scan_tips.py --repo /path/to/open-mathematics --cache /path/to/scan.sqlite
```

The scan deduplicates by blob ID and reads Git objects directly, with network fetching disabled. A second run with the same cache reuses completed work. Supply a replacement table in the same format with --tips to scan new revisions. Compare the reported counts with the record before interpreting the results. A hit requires inspection of the mathematical statement. A missing blob is outside the content search.

To revisit a tip, use its full hash with `git ls-tree -r` and `git grep -iE` in a clone containing that revision. For PDF-only work, feed `git show REV:PATH` into `pdftotext - -`. Compare the exact class of source graphs, the allowed inertia and the direction of the inequality before crediting a resolution. For a subsequent search, compare those hashes to the current heads and inspect changed statements.

No earlier proof or counterexample with the requested cubic scope was located in this search. A finite search cannot establish priority.\n\n## Follow-up on 24 December 2026

Eight of the 28 branch heads had moved. I repeated the statement search using the [updated table](checks/branch-tips-2026-12-24.txt) and [scan output](checks/scan-2026-12-24.txt). The 13,594 distinct blobs included 11,796 text or source files and 313 PDFs. Another 235 blobs were unavailable or above the size threshold and were screened by path. Of 13 text hits, eight belonged to this project, two were its index entries, and three were the earlier unrelated double-cover hits. The only matching PDF was the cubic preprint here.

To replay this snapshot, add `--tips checks/branch-tips-2026-12-24.txt` to the previous command using a clone that contains these revisions. The second search of the public literature, including preprint full text, found no separate proof or counterexample at the requested scope. The comparisons here describe the searches and do not establish priority.
