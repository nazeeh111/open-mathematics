# Exact search with linear working bits

The static $3\times n$ map-folding decision problem has a deterministic $O^*(432^n)$-time algorithm using $O(n)$ working bits. The algorithm enumerates the codes from the [column-prefix counting argument](general-bound.md#counting-valid-orders-at-a-depth) for the full map and verifies each by rescanning. It uses random access to the crease labels and current code. Repositioning a read-only tape head by scanning would add only a polynomial time factor.

## Code

The code contains two middle-row ranks in $[0,n)$, two $n$-bit words for the middle-row longitudinal pages, a length-$3n$ ternary word for the sequence of physical rows, and a $2n$-bit word for the transverse status of the outer layers in order of appearance. The code has at most
$n^2\,2^{2n}\,3^{3n}\,2^{2n}=n^2 432^n$
possible values, including malformed codes. The ranks specify which middle positions have missing incidences on a given longitudinal page. The verifier ignores the bits in those positions. With zero-based columns, the first cell has no page-1 incidence, and the last has no incidence on the page opposite $(n-2)\bmod 2$. For $n=1$, both longitudinal pages have no incidences.

## Verification with logarithmic scratch

A page word has an opening sign $+1$, a closing sign $-1$, or an absent sign $0$ at each rank. Check nonnegative prefix sums and a zero final sum. From an opening rank, scan forward with a counter initially set to one. Add signed events until the counter first reaches zero. The stopping rank is the opening's LIFO mate. From a closing rank, scan backward and subtract each signed event. The two procedures give the same matching when the page word passes the balance test. All counters are bounded by $3n$.

1. Check the code's lengths, alphabets, endpoint-rank bounds and its row counts. Check balance on both middle words, taking account of missing incidences. Start at the first endpoint rank and follow the mate on page $c\bmod 2$ to step from physical column $c$ to $c+1$. Stop after at most $n-1$ steps and require the resulting path to end at the stored last endpoint. Recompute the path separately for each possible rank and require one visit each. This rejects early stops, paths with repeated visits, and disconnected components. The resulting middle order is a bijection from columns to middle ranks, which translate into full layer ranks by counting middle symbols in the row word.
2. Reconstruct signs on a transverse page when needed. A middle symbol's column is recovered by rescanning the middle path. Its sign follows from that transverse crease's input label and checkerboard parity. A symbol from the corresponding outer row uses its bit, located by counting outer symbols before it in the row word. The remaining row has sign zero. Check balance and require each middle symbol's mate on this page to belong to the corresponding outer row. Balance guarantees that mates are assigned injectively, and the row counts give $n$ such outer symbols. Thus this recovers exactly one rank per physical outer cell and covers all ranks there. The two transverse pages already satisfy their directed crease comparisons and noncrossing.
3. For each longitudinal crease, recover both cell ranks and check their prescribed comparison. For each pair of longitudinal creases on one page, recover the four ranks and reject alternating endpoints. Transverse pages are distinct from the longitudinal pages, so these tests cover every remaining constraint in [Morgan's layer-order criterion](https://erikdemaine.org/theses/tmorgan.pdf#page=10).

An accepted code gives a valid layer order by construction. Every valid layer order supplies all the code fields, and LIFO recovery reproduces its order. Rank queries comprise a fixed nesting of bounded scans. For example, a middle-path pass costs $O(n^2)$, a transverse-event query costs $O(n^2)$, and recovering an outer cell rank costs $O(n^3)$. The final pair check uses $O(n^2)$ rank-query sets, yielding polynomial verification time. Only a constant number of indices, rank values, and counters are live at a time, so verification uses $O(\log n)$ bits of scratch in addition to the read-only inputs.

Enumerate the code fields with a mixed-radix counter and reuse the same writable code buffer. Each digit advance and verification costs polynomial time, giving the claimed $O^*(432^n)$ time and $O(n)$ working bits. Once a code is accepted, it can be returned directly or expanded with rank queries. Streaming the labels once into a packed array also fits in $O(n)$ working bits, since there are $5n-3$ labels. The logarithmic scratch bound for verification assumes it can rescan both inputs. It gives no logarithmic-space guarantee for a verifier required to consume them in one pass without buffering. A rank-sorted list of the cell IDs would take $\Theta(n\log n)$ bits to buffer, while the packed code takes $O(n)$ bits.

## Reproduce

[succinct.py](succinct.py) exposes the read-only verifier, a reference encoder, and the exhaustive code enumerator. The Python encoder and CLI may materialize rank tables and layer lists. The Python enumerator holds lists of digit references and string copies, so its object representation is distinct from a packed code. The bit-space bounds concern the algorithms above with a packed writable code and read-only repeated-access inputs.

Supply an existing order to check its certificate without running the exponential enumeration. Cell IDs and label order follow the [repository convention](README.md).

```sh
python3 succinct.py 6 111101110110101110111011011 13 1 7 8 2 14 15 3 9 10 4 5 11 17 16 6 0 12
```

Running `python3 succinct.py 2 0000000` enumerates the code space for an infeasible two-column assignment. The verifier round-tripped all 6, 60 and 1,368 layer orders for $n=1,2,3$ from [strip_join.py](strip_join.py). Of 3,000 deliberately modified certificates at those sizes, the 839 accepted certificates all decoded to layer orders in the independent enumeration for their labels.
