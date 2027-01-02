# From local colour statistics to finite unit-distance graphs

[Six-page paper](finite.pdf) · [LaTeX](finite.tex) · [Python check](heptagon.py) · [Independent C++ check](heptagon.cpp)

**No explicit seven-chromatic graph was obtained.** This note gives a finite construction conditional on a probability certificate, and an example that rules out a shortcut in searching for one.

## Turning a contradiction into a graph

Take several configurations, each with its own distribution on proper labellings. Require two pairs of the same length, possibly in different configurations, to have equal probabilities of matching labels. One distribution on a configuration must satisfy all its comparisons at once.

[Theorem 1](finite.pdf#page=2) turns a contradiction into copies of the configurations at specified positions. If the comparisons form a tree, one copy of each suffices. The example recovers the Moser spindle. Cycles may leave a translation or rotation to account for. Theorem 2 gives the cost of making the placement distributions agree to a prescribed tolerance. The exponential lower bound is specific to matching those distributions. It says nothing about the smallest possible graph.

## A test where imposing symmetry gives the wrong answer

On the [same 9,190 points](finite.pdf#page=6), the following statements all hold.

* The graph of all unit pairs needs exactly **three** colours.
* Requiring every pair and its translates to have the same equal-or-different answer in a single colouring requires **eight** labels.
* A probability distribution on proper **seven**-labellings with equal agreement probabilities for all pairs at the same distance exists by a random placement of the set in Isbell's tiling.

The finite construction in Lemma 4 turns tests on homomorphisms of an integer lattice into tests on individual labellings. Theorem 5 extends [Chengyi Fang's heptagon analysis](https://hexagonmath.org/pdf/2611.01438v1). Four consecutive levels admit an additive six-colouring. Five already require an abelian group of order eight, and the same eight labels work through the entire tower. This leaves the ordinary chromatic number of the larger modules undecided.

## Reproduce the finite checks

Run here with Python 3.10+ and a C++17 compiler. Neither program downloads anything.

~~~sh
python3 -B heptagon.py
c++ -O3 -std=c++17 -Wall -Wextra -Werror heptagon.cpp -o heptagon-check
./heptagon-check
~~~

Both programs regenerate the coordinates. In Python, `sample(directions()[1])` returns the integer tuples. A tuple gives the coefficients of the first twelve powers of the primitive 42nd root, starting with power zero. Divide by the square of one minus the seventh root specified in Section 5.

| Check | Python | C++ |
|---|---|---|
| Unit edges | Add the classified unit vectors at each point | Test all 42,223,455 pairs, with a finite-field rejection filter and exact arithmetic on survivors |
| Ordinary colouring | Delete vertices of degree at most two, restore and check labels | Verify the deletion criterion and count triangles |
| Additive lower bound | Cover binary and ternary forms by kernels, then change basis modulo seven | Search cyclic orders 4 through 7 directly in a mixed basis and test every pair of binary forms |
| Additive upper bounds | Power basis, using the sum formula for inverses | Mixed basis, using a geometric sum and conjugation |

Expected counts are 1,594 unit edges and 369 triangles. The two order-seven searches use different bases and normalizations. Their prefix counts appear on pages 5 and 6. These results are computer-assisted and have no Lean formalization here.

## When to reopen the search

The missing input is a family of manageable configurations with a rational score as in equation (1) whose summed minimum is strictly positive over **all** proper six-labellings. A proof restricted to additive colourings cannot provide it. For a proposed score, verify each minimum independently, then compute the residual motions before generating copies. The [earlier marginal tests](../marginals.md) and [unit-circle sequence](../compass/) supply no such explicit score.
