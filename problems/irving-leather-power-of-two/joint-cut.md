# Joint order-eight cut bound

Each row of the [joint replay](joint-cut.txt) bounds the number of stable matchings with at most the stated number of stable pairs. It applies the [width-252 certificate](sparse-width3.md), [exact six-person cost tables](refined-four.md), [inherited-factor projections](six-flow.md), [conditional opposite cells and the cost-four balance test](partial-cells.md) together. At each four-swap cut the two sides must pass the directed capacity test for the inherited factors as well as the undirected bin tests. All these conditions are necessary for the same actual cut. In the earliest-cut and most-balanced-cut bounds, the two cuts used in the proof may differ.

Run the build commands in the linked component notes, then run `python3 joint-cut.py | diff - joint-cut.txt`. The projection-only run and the single-condition runs remain available to compare which estimates affect a given budget.

The combined upper bounds for 60 through 64 stable pairs are respectively 280, 281, 290, 293 and 311. At most 59 stable pairs give at most 267 matchings. The unrestricted gap remains 268 through 311.
