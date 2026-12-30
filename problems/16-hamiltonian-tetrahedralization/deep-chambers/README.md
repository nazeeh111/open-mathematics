# Deep chambers of prescribed perimeters

[LaTeX](../perimeter.tex) · [PDF](../perimeter.pdf) · [arXiv package](../perimeter-arxiv.tar.gz) · [Reader’s guide](../guide.md)

The [paper](../perimeter.pdf) and its [source](../perimeter.tex) prove a marked traversal theorem and give rational examples. The fixed row of sites also appears in [Chambers in triangulated spheres and marked tetrahedralizations](../chambers.pdf). The [spanning polygon paper](../zipper-cycles.pdf) and its [source](../zipper-cycles.tex) give background on prescribing the opening turn.

## Replay

Use Python 3.10 or newer with assertions enabled. From this directory run the command below.

    python3 -B deep.py

Only the standard library and the two files in this directory are needed. The output first gives the number of checked port requests in the first chamber. Each remaining line gives the list of triples from the table in Section 6, the number of sites before stacking and the number of blocked triangles including the opening. Its last three pairs give the omission count and final cell count for each of the three turns in table order.

## Construction and checks

Each triple records the increments along the two lists and the number of concentric four-sided layers. The first two entries plus two give the chamber perimeter. The number of interior sites is that perimeter plus four times the last entry. In the nested construction, to reach the chamber boundary from a site on the last square one must cross back through every preceding layer.

The file row.py gives the three exterior fans at the opening, the rungs and end chambers, the turn coloring and circuit joining, and the exact support and exchange checks. This code is shared with the companion examples and is included here for independent replay. The file deep.py inserts the ring of midpoints and the inner layers. It uses rational arithmetic, taking powers of two for large weights and reciprocal powers for perturbations. Its choices of small rational height perturbations only need to make the upper triangles strict. The script verifies that they do so.

The checks include all three-cycles, the neighbors of every interior site on each chamber boundary, the angle signs, the supporting planes and the stacking point. A finite path search inside each chamber covers every triangle containing just one boundary site and tests the absence of adjacent omissions. The first input also exercises all 60 choices of two port endpoints and one additional port. The code performs the indicated exchanges and checks volume sums, boundary triangles, neighboring incidences on opposite sides of shared faces, traversals and end contacts.

The examples are simplicial. The exchanges used in these checks are strict. The geometric argument in the paper separately covers a free diagonal on a flat facet. The finite path search is for the five supplied inputs. The proof for unbounded parameters uses the Tutte path theorem.
