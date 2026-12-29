# Connecting paths across triangular annuli

[Paper](../triangular-annuli.pdf) · [LaTeX](../triangular-annuli.tex) · [Submission package](../triangular-annuli-arxiv.tar.gz) · [Lean scope](../lean/README.md#hexagonal-layers)

A cut through a traversal can expose several paths at once. To continue them, keep the positions of their ends and record which ends are connected. Joining two ends of the same path too early would trap a closed circuit.

Each layer consists of triangles pointing alternately toward the two rims. Its triangle dual is a cycle of length $2m$. The number $2k$ of active sides stays fixed. For $k\ge2$ with $h=m-2k>0$ unused sides, Theorem 1.1 gives a sufficient length

$$
T(m,k)=40m+3k\left\lceil\frac{2k}{\min(h,k)}\right\rceil.
$$

At every length at least $T(m,k)$, all noncrossing targets are possible except for the parity restriction in the theorem. It applies only if the input pairs join even and odd indices in cyclic order and $m$ and $k$ have different parity. The worst necessary length grows as $m+k^2/h$, up to constants. The theorem allows a crossing input.

## Check the geometry

Run these commands here with Python 3.10 or later and assertions enabled. No third-party packages are needed.

```sh
python3 -B verify_mesh.py
python3 -B example.py
python3 -B test_route.py
```

* [example.json](example.json) contains 444 integer points, a triangular section, both host contacts, 48 rows of choices and an ordered list of 879 tetrahedra. The final hull has 872 facets including two nonagons. Section 8 prints the rows in compressed form and gives the supporting-plane proof.
* [verify_mesh.py](verify_mesh.py) checks the geometry, both polygon triangulations, all three stackings, the section and the ordered cone. It recovers the cuts from the order. The cone proof of Section 7 gives coverage and intersections from the supporting planes. This reader is specific to the construction.
* [example.py](example.py) recreates the certificate and compares it byte for byte. It uses a shorter strip than the sufficient bound.
* [test_route.py](test_route.py) walks the cycle links independently of the constructor. The deterministic suite covers 128 constructions and 174,073 layers through 50 contacts. It checks 24 parity rejections, tests cyclic reindexing and rejects eight corrupted certificates.

## Try a different pair of ends

In [route.py](route.py), `State.read` takes pairs of positions numbered from zero. The output of `construct` has one bit per contact at each layer. Bits follow the inherited cyclic labeling of Lemma 2.1. Here the input pairs cross, so the sign test is unnecessary.

```python
from route import State, construct, threshold
from test_route import follow

start = State.read(5, [(0, 2), (1, 3)])
target = State.read(5, [(0, 4), (1, 2)])
rows = construct(start, target, threshold(5, 2))
assert follow(start, rows) == target.pairs()
```

The constructor assumes $k\ge2$ and $h>0$. Section 2 handles the other cases. A refusal below the sufficient bound is inconclusive, including when `try_short=True`.

## Exhaustive small checks

Compile [enumerate.cpp](enumerate.cpp) with a C++20 compiler and assertions enabled.

```sh
c++ -std=c++20 -O3 -Wall -Wextra -pedantic enumerate.cpp -o enumerate
./enumerate
```

For widths five through eleven the program checks 47,628 input states and 790,410 transitions. There are 68,878,041 pairs of an input and a noncrossing target. Across the 16 parameter pairs the largest first length of permanent agreement is 13, at width ten with two paths. Checks with cyclic caps through length 14 include widths three and four. They recover 3,040 Hamilton cycles at width five and length five, and 1,232 at width six and length four, including 1,104 of type four.

For a general polytope one still needs suitable end covers and layers or another way to join the prescribed contacts.
