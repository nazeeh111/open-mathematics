
# Stationary allocations for the Shannon capacity of the seven-cycle

[Paper](main.pdf) · [LaTeX](main.tex) · [Source and data bundle](arxiv.tar.gz) · [Attribution](NOTICE.md)

The [stationary construction](trees.tex) gives $\Theta(C_7)>3.258850165564$. It reuses both sides of each internal node. The [allocation](allocation.json) has 52 policies selected by the row and the mark number. All 7,992 required conditional comparisons agree on the relevant policy. The [exact inequalities](stationary.tex) control the number of positions needed at the parent and their contribution to the weight.

[The primary program](flow.py) computes 19 weights and two rational bounds for the balance equations. The [second program](../audit/stationary.py) propagates the endpoint frequencies through the alternatives and reproduces every gain floor in [result.json](result.json). The smallest relative gain is at width four, role $Q$, and exceeds $1.9624\cdot10^{-10}$. The [integer replay](integral.py) solves the equations by elimination and verifies all 61,839 alternatives in the pooled multinomials. The common multiplier before the $10^{500}$ padding has 38,803 digits. The [finite witness](trees.tex) is specified by formulas that include this multiplier. Each of these calculations uses only integer arithmetic.

## Preceding bounds

The [first counting inequality](counting.tex) allows signed gains and losses to be combined. The first three tests concern this earlier form of the construction.

| Construction | Strict lower endpoint | Lower estimate for the logarithmic gain, in units of $10^{-35}$ |
| --- | --- | --- |
| [Mira](https://github.com/Mira-Cult/math/tree/44be71fb362c08654b3280fdbece605ba0db4583/notes/combinatorics/shannon-capacity) | 3.258849407268533348890148094957 | 8,583,334 |
| Change NVAB to ZVAB in the four-entry rule | 3.258849407503533348890148094957 | 245,066,130,380,883,738,188,254,412 |
| Also vary the size of the secondary groups | 3.25884941026 | 5,629,086,702,911,696,807,545,965 |

The first threshold is Mira's result. Mira's original three tests also pass with exactly the published integer margins. The second and third rows were established in [the preceding version](https://github.com/nazeeh111/open-mathematics/tree/d5190221b4f460abf17b0c3beccfadd7f5af3de5/problems/40-shannon-capacity-c7/marks). The 300 positions form one part of a construction using many copies. No count at length 300 alone is claimed to have these rates.

## Run from the parent problem directory

Python 3.11 or newer and a C11 compiler suffice. The checks work offline.

```sh
python3 -B marks/check.py
python3 -B marks/flow.py
python3 -B marks/integral.py
mkdir -p .work
cc -O3 -std=c11 audit/allpairs.c -o .work/allpairs
cc -O3 -std=c11 audit/conditional.c -o .work/conditional
python3 -IB audit/marked.py .work/allpairs .work/conditional
```

The [binary grammar](geometry.py) and [interpreter](program.py) test 695 internal pairs. They test all pairs among the 6,329 marked rows and again among the plain rows. The [separate checker](../audit/marked.py) uses translated cubes and scans every pair, including the 63,369,790 pairs in the side codes of widths three to nine. For the marked rows, 8,604 comparisons need the first conditional witness and 2,580 the second. The [alignment proof](geometry.tex) shows how these witnesses lead to a separating coordinate in the actual messages, including cases where the coordinate occurs in a different copy.

The [original calculation](weights.py) and [extension](groups.py) propagate weighted counts. A [reverse calculation](backwards.py) instead tracks the frequency of each request. Both calculations round outwards at the indicated integer scales. The [second group checker](../audit/panels.py) reconstructs the 120 assignments independently, packing polynomial coefficients as base-$2^{1024}$ digits. The complete source bundle contains the mathematical inputs in plain JSON. Its checks require no git history or source checkout.

## Reconstruct the input and repeat the search

```sh
python3 -B fetch.py .work/donors
python3 -B marks/prepare.py .work/donors
python3 -B marks/search.py .work/marked-search
```

The [normalizer](prepare.py) reads the four pinned Mira and Sparks files as data and checks the resulting JSON byte for byte. It reads only specified literal tables from the upstream Python input. It never runs downloaded code. The uncompressed SHA-256 of [the numerical grammar](ingredients.json.gz) is `bd89289cda4b9d9866723e28148ce5382e861060d90cc9a7874c650f28611485`.

The [local search](search.py) first checks changes of one letter that keep each total and improve the distinguished role count in all nine widths. Both FVAB and ZVAB pass the screen. We use ZVAB. For each secondary request it scores $5^4$ possible tuples of panel sizes using the original rate and stores the result by input digest. A restart uses the completed entries. The search is a way to find the data. The two checks above are independent of its estimates, choices and cache.

For all [18 earlier finite witnesses](comparisons.json), the program verifies the rate comparison by integer powers. For the strongest asymptotic comparator it uses the finite realization in Section 4. See the [upstream replays](../README.md#replay-prior-work) for the earlier finite geometry. The repository's separate Lean proof covers a weaker lower bound and the all-powers upper comparison. The marked construction uses a mathematical proof with executable certificates.
