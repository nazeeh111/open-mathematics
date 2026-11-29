# Escaping a family of minimum hitting sets

Fix a target q. Choose suffix depth k and prefix depth p. Let F be the family of inverse images of q under words of length at most k, including the empty word. A hitting set meets every member of F. A set that misses a member has an avoiding suffix of length at most k.

Choose a size r for which at least one word of length at most p has an image of size r. Let h be the rational linear rank of the incidence rows of all such images. Let U consist of all nonnegative integer rows of total mass r whose support hits F, and let b be their rational linear rank (zero for an empty family).

**Escape criterion.** If b < n, there is an avoiding word of length at most
`p + max(0, b − h + 1) + k`. The bound applies to every complete, strongly connected, synchronizing DFA. It can be checked with a selected subfamily of prefix images using its rank as h.

To prove this, put one token on each element of each prefix image in turn. A letter pushes forward the corresponding row of token counts linearly, preserving total mass. Let Wᵢ be the span of all rows obtainable from the initial collection within i further letters. W₀ has dimension h. Equality of two consecutive spans makes the span invariant under every letter, so growth stops permanently. Synchronization followed by strong connectivity gives a reset word to each state. The eventual span contains every coordinate row scaled by r and therefore has dimension n. Consequently Wᵢ grows by at least one dimension per step until it reaches full dimension. Once its dimension exceeds b, some actual token row lies outside the span of U. Its support misses a member of F, giving the final avoiding suffix.

The test has an integer interpretation. If F has a hitting set smaller than r, pad that set to a row of mass r−1 and add one token at each possible state in turn. The resulting n rows are independent (their differences generate the zero-sum subspace and each has positive mass), so b=n. Otherwise U is exactly the set of incidence rows of the size-r hitting sets. It is empty if all hitting sets have size greater than r. This lets the checker enumerate supports and compute the ranks by exact integer elimination.

## A sharp instance where pooling prefixes matters

In the published five-state example, the letters are (1,0,0,4,3) and (0,2,3,4,1) with target zero. At k=3 the inclusion-minimal fibers are {0}, {1,2}, {1,4}, {3,4}, witnessed by the empty word, a, ba and bba. Their minimum hitting sets are {0,1,3}, {0,1,4}, {0,2,4}. All three are reached by depth four via aba, abaa and abab. Their incidence rows have rank three. Thus r=3, h=b=3, and the bound is 4+1+3=8. A single starting row with these same depths would only give ten. The [existing Lean certificate](../../lean/A5.lean) independently proves sharpness.

The script tests every prefix-rank increase and suffix depth up to the target bound, omitting suffix depths where reverse search has already found an avoiding word. In the saved examples it certifies both equality cases at n=5 and n=7. The separate stress test checks the proposed criterion against seeded high-distance targets whose alphabet contains an (n−1)-cycle. Its loop limit and selection predicate are in the source. Whether every hard target admits such a certificate within the conjectured budget remains open here. In particular, whenever attainable prefix ranks exceed the suffix-family transversal number, the span of U is full and this argument cannot force any progress.

From this folder run

```sh
python3 check.py | diff - results.txt
python3 stress.py
```

The two columns after the known distance give the best one-prefix and pooled certificates. Each tuple gives total bound, suffix depth k, prefix depth p, rank r, admissible-row rank b, and initial dimension used. `None` means this version did not certify the target budget.

The criterion also explains why a saturated set of holes in the almost-circular case can be forced to move quickly. If every live mask consists of the fixed point and one alternating half from each of g disjoint even cycles, its affine dimension is at most g. Synchronization forces escape within g+1 steps. The [cyclic proof](../cycles/almost-circular.md) supplies the rotation cost after escape.

The [three-cycle stress test](three_cycles_stress.py) replaces the long outer cycle by three cycles and retains only strongly connected synchronizing automata with target distance greater than n. It found a pooled certificate on all 50, 50, 50, 17 and 7 qualifying trials retained at n=7,…,11 respectively. The one-long-cycle test retained 50 at each size from 7 through 10. These selected trials test the criterion's coverage and do not supply an all-automata theorem.
