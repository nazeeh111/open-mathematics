# How to tile what the certificate leaves out

[Illustrated paper](uniform-stairs.pdf) · [TeX](uniform-stairs.tex) · [Source archive](uniform-stairs-arxiv.tar.gz) · [Python tiler](stair_reader.py) · [Application to pallet loading](marked-lines.md)

Suppose a verifier knows the positions of twelve tiles on a pallet and must find another nineteen. After removing the twelve tiles and the known gap, it sees a region made of unit squares. The [marked lines](marked-lines.md) ensure that every missing cell has a path to the outside. The algorithm below takes that region as input and completes it whenever possible.

## Statement

Give the lower left corners of a finite set of closed grid squares. Their union must have connected complement in the plane. Equivalently, absent cells can reach the exterior by crossing shared edges. Components of the supplied region may touch at vertices. With coprime integers $2\le a<b$ supplied as input, the algorithm finds an exact tiling by $a\times b$ and $b\times a$ rectangles or decides that there is none.

The running time is polynomial in the **number of listed cells** and the input bit length. This distinction is essential on a pallet specified by binary dimensions. The [certificate reader](marked_lines.py) checks a lower bound on the word length before building the small grid it needs.

## What makes a boundary choice safe?

A tile traversed around its boundary contributes a trivial word in each of two groups. To calculate one of the words, record signed horizontal and vertical steps modulo $a$, combine successive steps on the same axis and erase zeros. For the other word use modulus $b$. Each group keeps the order of steps on different axes.

In [Example 2.1](uniform-stairs.pdf), start at $(0,0)$, walk right six units and up three. One tile covers $[2,6]\times[-1,2]$. The open segment at height zero from 2 to 6 runs through its interior. A detour along the lower side has the **same** reduced word modulo 4. The words differ modulo 3.

Thus the single-group endpoint condition in [Rémila, Definition 2 and Proposition 2, p. 318](https://link.springer.com/content/pdf/10.1007/s00454-005-1173-3.pdf#page=6) alone cannot justify the path. This observation concerns one implication in the proof. The example gives no counterexample to the fixed-pair tiling theorem.

The paper works with both groups. In a minimum tiling it follows actual tile boundaries through a sequence of rectangular blocks, comparing turns to force a removable top block. With endpoints fixed, the search remembers only the current layer and position of the path. Merging compatible prefixes avoids enumerating every possible path. Removing each selected block along an exposed edge preserves connectivity of the complement.

## Try it

~~~python
from stair_reader import tile

cells = {(x, y) for x in range(6) for y in range(5)}
result = tile(cells, 2, 3)
assert len(result) == 5
covered = [(i, j) for x, y, w, h in result
           for i in range(x, x+w) for j in range(y, y+h)]
assert len(covered) == len(cells) and set(covered) == cells
assert tile(cells - {(0, 0)}, 2, 3) is None
~~~

Each output tuple gives the lower left corner, width and height. The empty region returns an empty list. A supported region with no tiling returns `None`. A hole or unsupported dimensions raise `ValueError`.

## Replay the proof examples

Use Python 3.10 or newer from this directory.

~~~sh
python3 -B stair_examples.py
python3 -B stair_counterexample.py
python3 -B stair_holes.py
python3 -B audit_uniform_stairs.py
python3 -B audit_stair_paths.py
~~~

- [The opening construction and five-tile example](stair_examples.py) check the figures, 40,712 transitions between sections and the two excluded delays. [Smaller variants](stair_counterexample.py) use three tiles with relative endpoint labels.
- [The domain tests](stair_holes.py) check a hole formed by components meeting at corners and separate components $2^{300}$ units apart.
- [The exact-cover audit](audit_uniform_stairs.py) checks 1,035 inputs. It finds 810 negative cases and enumerates 249 tilings on the 225 positive ones. [The path audit](audit_stair_paths.py) compares direct enumeration with the layered search on 1,327 endpoint pairs. These finite checks accompany the proofs in Sections 3–6.

[Prior work and scope](prior-work.md#certificates-by-allowed-waste) · [Papers by topic](PAPERS.md)
