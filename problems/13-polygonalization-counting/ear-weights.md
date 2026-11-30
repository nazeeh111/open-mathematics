# Directed ear weights cannot normalize deletion

Fix a point set $P$ in general position and orient every simple spanning polygon counterclockwise. A directed corner $(a,b,c)$ consists of three consecutive vertices in that traversal. It is an ear if the angle at $b$ is convex and the relative interior of the shortcut $ac$ is in the polygon's interior. Deleting $b$ then gives a smaller simple counterclockwise polygon. The ear is equivalently a positively oriented corner with no other point of $P$ inside triangle $abc$.

Indeed, an interior shortcut and the two incident boundary edges enclose an ear triangle, with no other polygon vertex in its interior. Conversely, suppose the corner is convex and the triangle is empty. Another boundary edge could enter the triangle only through the shortcut or a triangle vertex, because the other two triangle sides are polygon edges. A straight segment cannot enter and exit through the shortcut. A segment incident to $a$ or $c$ also cannot enter and then exit through that same line. With no other triangle vertices incident except along the two original polygon edges at $b$, this excludes all other boundary edges from the triangle and the relative interior of the shortcut. The triangle is inside the polygon near the convex corner, so the shortcut is interior.

Consider the rule that assigns one weight $w_{abc}$ to each possible directed ear of $P$, then sums those weights over the ears of a polygon. The weights may depend on the whole point set and can be arbitrary signed real numbers. A normalization to total weight one on every polygon would make the sum over all weighted, ear-marked deletions equal the polygon count.

The following seven labeled points give a counterexample.
```text
(5, 16), (40, 15), (2, 12), (45, 15), (13, 32), (20, 25), (15, 47)
```
Let $e(C)$ be the 0–1 incidence vector indexed by directed ear triples of a polygon $C$. The 14 polygons and integer coefficients in [the verifier](verify_ears.py) satisfy
$$
\sum_C \lambda_C e(C)=0,\qquad
\sum_C \lambda_C=-1.
$$
If weights normalized every polygon, taking the dot product with the first identity would give $0=-1$. The contradiction does not use positivity and applies to any common nonzero target by rescaling. Although the input orders in the certificate are rooted undirected spellings, the verifier reorients every cycle counterclockwise before indexing ears. In that orientation a convex ear's ordered endpoints are uniquely determined by its center and unordered neighbors. Allowing weights on ordered triples is therefore fully covered.

Run `python3 -B verify_ears.py`. It checks simplicity and noncollinearity, compares the empty-triangle and interior-shortcut tests for every convex corner in the certificate, and evaluates both integer sums directly. The certificate concerns weights supported on convex removable ears and fixed independently of the polygon. It gives no obstruction to rules using non-ear turns, polygon-dependent weights, or states that track a sequence of deletions.
