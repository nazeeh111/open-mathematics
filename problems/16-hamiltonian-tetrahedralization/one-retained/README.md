# Retaining one tetrahedron in a Hamiltonian tetrahedralization

[Paper](../one-retained.pdf) · [LaTeX](../one-retained.tex) · [Self-contained arXiv source](../one-retained-arxiv.tar.gz)

Start with the cone from the degree-five vertex $q$. The walk can run from boundary face $F_0$ to $F_1$ with no mesh change. Now request the pair $F_0,F_4$ and require one specified tetrahedron $D$ to stay. In every realization of the five-connected examples, the smallest number of original tetrahedra lost is $2k$ and the minimum number of strict flips is $k$. The path itself may change arbitrarily.

For every positive integer $k$ the paper also constructs a realization where one flip suffices if $D$ can go. Two such choices of flip have only $D$ in common among their lost cells. This gives the smaller optimum even with any other individual cell specified for retention.

A second family of realizations of the same graphs has the opposite behavior. Every mesh discarding $D$ loses the entire star of one edge. The optimal loss when $D$ is forbidden is then $15k+6$ and the flip distance is $15k+4$. The paper gives all minimizing meshes for the original retention question. There are at least $(k+1)3^k$ of them.

The proof concerns prescribed passages. Every example already admits an ordinary Hamiltonian path and gives no negative answer to [TOPP Problem 29](https://topp.openproblem.net/p29).

## Run the calculations

Use Python 3.10 or newer, with assertions on. All code uses the standard library. From this directory run

```sh
python3 -B routes.py
python3 -B audit.py
python3 -B examples.py
python3 -B sharp.py
python3 -B erase.py
python3 -B check_text.py
lean -t0 -s 40000 -j1 -DwarningAsError=true RankCost.lean
```

* [routes.py](routes.py) enumerates the ordinary path covers in the pentagon by leaving exactly one unused side at each visited triangle. It traces paths through the joins, rejecting closed components. The tables for $Y,X,H,A,B$ have sizes 10, 13, 19, 26, 21. All eleven rows in the construction table are checked, including each of the three possible single omissions for request 02.
* [audit.py](audit.py) rebuilds the local tables by two-colorings. It uses a separate incidence representation and does not import the route generator. It checks the Lean input rows and tests the bound on clean and marked intervals for lengths through 41, permitting all partial matchings including crossings inside each marked interval. The bound for arbitrary lengths follows from the proof in the article.
* [surface.py](surface.py) builds the surface and candidate coordinates. Its exact harmonic elimination and plane propagation adapt [an earlier construction](../bent-layers/coordinates.py). The first drawing puts weight 100 on two edges and weight one on the others. In the second drawing two spokes have weight $10^{-4}$, the remaining spokes at $p$ have weight $10^{-8}$, and all other edges have weight one. Rounding produces test inputs. The theorem for arbitrary realizations and the lifting argument use no rounding.
* [examples.py](examples.py) verifies the strict facets, all edge incidences and the short-cycle criterion on the input graphs. It verifies each of the four traversals for each $k$ from 1 to 3. It tests insertion by opposite-sidedness and strict determinant signs, and checks cell volumes, the volume sum, the exterior, every pair of cells at a shared triangle, the two ends, the cells lost and the entire path. Every filling is a cone or its explicit modification by strict disjoint flips.
* [sharp.py](sharp.py) verifies the eleven possible omissions, the proof that at least three applicable sides are free, and the formula for counting optimal meshes. For $k=1$ it checks all attaining choices. For $k=2,3$ the default tests include every possible position of the turn and two choices of a free side at each other special position. `python3 -B sharp.py --extended` checks all 1,727 and 1,875 loss-minimizing meshes in the two $k=2$ examples.
* [erase.py](erase.py) constructs the second realization, where the projected pole is inside every triangle over the designated boundary edge. It verifies each strict flip reducing the edge star and the final inverse flip. It also checks the full passage, with the exact face and volume tests in examples.py. Here the two requested optima use different final meshes according to whether the specified cell must stay or must go.
* [check_text.py](check_text.py) compares both printed path tables, the three orders around the fan, the candidate list and the counts in the article with the supplementary programs. It uses the source file immediately above this directory.

| $k$ | Sites | Facets | Cells before changes | Cells retaining $D$ | Cells releasing $D$ in the first realization |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 80 | 156 | 151 | 152 | 152 |
| 2 | 137 | 270 | 265 | 267 | 266 |
| 3 | 194 | 384 | 379 | 382 | 380 |

## Export coordinates and paths

For the middle row, for example, use

```sh
python3 -B examples.py --json 2 > sample.json
python3 -B erase.py --json 2 > second.json
```

In both files the vertex labels are the zero-based indices of `vertices`. The distinguished vertex is zero. `contacts` lists the five facets at zero in order from $F_0$ to $F_4$. The value of `fixed` is the sorted set of four vertex labels of $D$. In the first file the `initial` record gives the passage to $F_1$. The records `retain`, `release-left` and `release-right` give the three passages to $F_4$. Each traversal consists of actual tetrahedra in visiting order. Pairs in `flips` index the original far triangles in `faces` with the visited cell first. Volumes are multiplied by six. All signs and volumes are checked directly on the integers in the exported file.

In the second file the records `retain` and `omit` contain the two passages to $F_4$, the latter with a complete replacement of the star of `edge`. The ordered `link` determines the sequence of strict exchanges in Section 9.

For $k=1,2,3$ the expected SHA-256 digests of the first compact JSON, including its terminal newline, are

```text
db5ea7e3a618a14b434b788e02ed1d48126538555b200c8509d2bb736c70832c
5593f1923a4bf2f7bdc8fdefde39068f78a93e00491053807b3f7462fa5b2de8
38be2c398b90a87bba2242af23b6faa3878789b90e49544f6d9200171f257054
```

## Lean scope

[RankCost.lean](RankCost.lean) was verified with Lean 4.19.0 and the standard library. The paths and charges are inductive records. `potential` proves the inequality on level changes, `expense` the bound on the sum of component charges, and `loss`, `sharpBound` and `flipCount` the numerical consequences when the incidence and counting conditions of the paper hold. The last two checks, `rise` and `endRule`, verify the local implications on the actual lists of even matchings. Their reports are axiom-free. Across all eight reports the only dependencies are `propext`, `Classical.choice` and `Quot.sound`. There are no admissions, problem-specific axioms or external decision procedures.

Deriving these records from arbitrary meshes, proving the geometry, constructing the local tables, realizing the graph and verifying the example meshes are outside the Lean development.
