# Path labels in rectangle tilings

[Illustrated paper](transport.pdf) · [TeX](transport.tex) · [Source bundle](transport-arxiv.tar.gz) · [Papers by topic](PAPERS.md)

The paper proves a bound for representing a given tiling's path labels.
The executable records two plane graphs, then answers walks using just
one access word per vacancy in each group. A syntactically valid graph
by itself gives no proof that a corresponding packing exists.

For walks specified by binary run lengths, see [the bit-time companion](bit-probes.md).

## The example in Figure 1

With Python 3.10 or later, run the following in the directory containing
the transport modules. The modules use only the standard library.

```python
from transport_queries import Transport

tiles = [(0, 0, 3, 2), (3, 0, 2, 3), (2, 3, 3, 2), (0, 2, 2, 3)]
holes, data = Transport.encode(5, 5, 2, 3, tiles)
assert holes == [(2, 2)]
read = Transport(5, 5, 2, 3, holes, data)
straight = read.query([(2, 0), (2, 2)])
left = read.query([(2, 0), (0, 0), (0, 2), (2, 2)])
right = read.query([(2, 0), (3, 0), (3, 2), (2, 2)])
assert straight == left == right
assert straight == {2: (), 3: ((0, 1), (1, 2), (0, 2))}
print(straight)
```

Coordinates start at the lower left. Each tile record gives its lower
left corner, width and height. The input sides satisfy 2 ≤ a < b and are
coprime. Each query is a list of grid points with axis-parallel steps,
starting and ending on a wall or vacancy perimeter. Long segments are
allowed. Each answer is a dictionary indexed by the group modulus.
A pair (0,e) means e steps right, and (1,e) means e steps up, with
powers reduced modulo that group's order. The empty tuple is the
identity. Here the second modulus gives the word U V² U².

## Data and guarantees

The unit vacancies in the example are exactly the missing board cells.
The sorted vacancy list is supplied separately. The value data[d] is
a string of binary digits representing the corresponding field sequence.
The description length is the number of these digits. A Python string
can occupy more memory. Construction and decoding are polynomial
in the numerical parameters of the paper. For large binary dimensions
one needs separate bounds on the numerical size before expanding.

* `transport_graph.py` builds the flows, opens empty faces in an order
  determined by the dual graph and extracts weighted arcs.
* `transport_normal.py` records normal crossing counts and computes
  geometric crossings over exact rational numbers. Its internal
  `decode` function replays trusted intermediate data.
* `transport_codec.py` serializes the fields and checks submitted records.
  The reader tests local triangle counts before allocating intersection
  points. It rejects unmatched ports, closed curves without ports,
  inconsistent endpoint data and nonconservation at unmarked vertices.
* `transport_queries.py` provides the interface above. It reads only the
  protected paths from the decoded graph. It then uses Proposition 4.2 to
  evaluate all walks. The physical checks on tiles belong to the encoder.
  Applications using guessed labels must check their resulting geometry.

The rectangular-hole corollary has its own geometric test below.
The public Transport class takes unit vacancies.

## Replaying the checks

Use the ordinary interpreter with assertions enabled.

```sh
python3 -B replay_transport.py
python3 -B audit_transport_queries.py
python3 -B audit_transport_codec.py
python3 -B audit_transport_faces.py
python3 -B audit_transport_holes.py
python3 -B audit_transport_shells.py
```

The first replay checks 200 paths and 166 occupied line intervals on
five physical tilings. The query test checks 96 paths in both groups,
including their reversals, and rejects 15 invalid queries. The binary
reader test uses an independent rational crossing calculation on 30
graphs. It checks 710 loops, 168 vacancy paths and 150 rejected records.
The independent face test uses 256 graphs and checks 25,392 based walks
and 16,304 paths to vacancy corners. Its drawings and choice of edges to
delete can differ from those of the encoder. The rectangular test uses
17 physical boards and 62 perimeter probes. Finally the lower-bound
test constructs 316 boards and checks 510 fixed loops along tile edges.
These finite checks complement the proofs in the paper.

## Exact perturbation in the implementation

Section 4 describes a general choice of rational waypoints. In the
implementation the translated points all move by (z,z²), where
z = N⁻⁵⁰. The first and last endpoints stay fixed, and a displaced
midpoint is added where necessary. Here is why the fixed choice works.

In the coordinates scaled by four let D = 100 N⁴. The two coordinates
of a port have a common denominator dividing D times a positive integer
at most 4H. A midpoint between successive ports therefore has a common
denominator at most 2D(4H)². A rectangle center has denominator dividing
2D. Each internal edge either goes from such a center to a subdivision
vertex or joins two rectangle corners across a shared side. A crossing
of a decoded edge consequently has common denominator at most
2D(4H)²(32N+1), bounded by N¹² since N ≥ 18. The original arcs, the
additional midpoints and all query waypoints obey the same bound.

Clear the three point denominators in an orientation test. The resulting
determinant has the form A + Bz + Cz² with integer coefficients of
magnitude below N⁴⁰. The quadratic term in the two-component translation
vanishes by alternation of determinants. Each coefficient prior to
clearing has magnitude at most 32N² by the coordinate bounds. For a
moving point against a fixed line the last two coefficients cannot both
vanish. The same applies to a moving segment against a fixed vertex,
using its direction when both ends move, or the vector from the fixed
end to that vertex when just one moves. A fixed endpoint used this way
is distinct from every tested vertex. Hence each required strict test
is nonzero. A fixed endpoint cannot lie on an edge being crossed.

For the encoded arcs, nonincident segments before translation are at
distance greater than N⁻³⁸ by the same determinant bound applied to
a vertex and a segment, or by the endpoint distances. The first and
last short parts stay in their original order along a subdivided
segment. Each incident direction at a port leaves its square strictly
outward. This translation thus preserves disjointness and the port
pairings. For a grid query the perturbation fixes the endpoints and
stays clear of all punctures. All calculations use rational arithmetic.
