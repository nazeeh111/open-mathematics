# Reproduction and scope

Use Python 3.12 or newer with the standard library. From the paper directory or the extracted `anc/neighbourhoods` directory run the following commands.

```sh
python3 -B checks/estimates.py
python3 -B checks/local.py
python3 -B checks/words.py
python3 -B checks/edges.py
sh lean/verify.sh
```

For `words.py` in the archive the article sources are two levels above the ancillary directory. The reader recognizes both layouts. The [formal instructions](../lean/README.md) include the optional second kernel. The proof of the general girth bound uses no graph census.

## Inequalities

[estimates.py](estimates.py) uses rational arithmetic. It clears fractional exponents before comparing positive quantities. For the logarithm estimates use the first two terms of the positive series for twice the inverse hyperbolic tangent at one third, giving ln(2) > 56/81. The inequalities at the breakpoints apply throughout the indicated intervals by monotonicity. For the last interval of the depth function each increase of 24 in length increases the level by one. For a shortcut or the first two balls an increase of 48 therefore raises the allowed level by two and the level required at the shorter length by just one.

For each row of the final small-cut calculation, given an integer p, solve the strict upper bound on x by rounding up and subtracting one. The upper envelope for the right side of the first-neighbourhood inequality increases with x. Substitution of this largest possible x is sufficient to exclude all larger pairs than those claimed. The bounds with d = 2.9 use the extra inequality only when p > 52.

## Local counts

[local.py](local.py) groups incidences at an outside vertex into the fixed zeros contributed by one ordinary component, other zeros, and ones. Each triple consists of nonnegative integers with sum between one and four. Every boundary of size eight or ten with five or six fixed zeros determines one multiset of these triples. The recursion lists the entries in nondescending order and subtracts their two costs from the remaining totals. Each step consumes at least one incidence. This counts all possibilities, including some that may have no graph realization.

For a separate signed test take two copies of the complete bipartite graph with parts of size three and four. Use two shared vertices, each joining two of the four vertices in the larger part of each copy. Mark one edge per copy. The test enumerates every nonempty proper shore, switches the marks on connected sets along a tree, and maximizes over disjoint sets by choosing one set and recursing on the unused vertices. This example is 4-edge-connected with a separator of two vertices. Its purpose is to test the signed lemma. It has girth four.

## The example with 297,651 vertices

[words.py](words.py) parses the four pairs and four words in the article source `example.tex`. It normalizes products of matrices by the first nonzero entry. It checks the generators, the three generating products, both alternating cycles, the endpoint distances and a surviving cycle of length 16. It tests every word of length at most seven without consecutive identical letters. Any shorter even cycle than 16 splits into two such paths, which have different words since the four generators are distinct involutions. The determinant test gives bipartiteness of the starting graph. The checks include three mutations that must be rejected.

[edges.py](edges.py) starts afresh with quaternion multiplication. It generates the component of the identity and checks all its incidences. For the girth check each nontree edge of the breadth-first search is examined at least once, from the end of lesser depth or the first end processed in case of equal depths. Tree edges are skipped on first discovery and point towards smaller distance on reversal. A nontree edge with end depths a and b gives a cycle of length at most a+b+1. Conversely translate a shortest cycle to pass through the root. An edge of that cycle outside the tree has a+b+1 at most its length, by using the two paths to its ends after removing that edge. Thus the minimum equals the girth.

The reader then constructs two copies, rewires the marks, and checks the four distinct neighbours at each of the resulting vertices. For each simple even cycle of the proposed partition it removes both directed incidences of every traversed edge. Every removal must succeed and no unused slot may remain. The expected counts are 2 cycles of length 16, 11,022 of length 54 and one of length 82. The connectivity and cut arguments are given in the paper.
