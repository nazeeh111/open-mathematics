# Eleven vertices with nine vertices of outdegree five

Every eleven-vertex tournament having at least nine vertices of outdegree five admits a reversal strictly decreasing the total number of simple directed cycles. In every regular tournament of this order, reversing any arc strictly decreases the total. Each directed pair can serve as the marked pair in the enumeration, and all 67,709 regular marked encodings pass the first test. The constant sum of the outdegrees forces the two designated remaining degrees to be 5−r and 5+r for some r from zero to five.

Select two vertices whose complement consists entirely of vertices of outdegree five. Call them x and y in the order x → y, and delete them. Every remaining vertex now has degree 3, 4 or 5. Enumerate these nine-vertex tournaments up to isomorphism by single-vertex extension, using the canonical adjacency word from the [order-ten enumeration](order-ten.md). At intermediate order n, a degree above 5, or one which cannot reach 3 in 9−n further extensions, permanently prevents eligibility. Deletion from any eligible nine-vertex tournament therefore supplies a sequence of parents surviving all filters.

To recover the marked vertices, an old degree-three vertex must beat both, and a degree-five vertex must lose to both. Each degree-four vertex chooses exactly one of x and y to beat. Exhausting that bit mask produces every eligible tournament with a designated directed pair, up to relabeling of the base. Repeated isomorphic extensions have no effect on coverage.

For every encoding first test x → y, then other arcs as necessary. For u → v, let p(u,v) count simple directed paths starting at u and ending at v, including the direct arc. A reversal changes the total cycle count by p(u,v)−1−p(v,u), since adjoining the distinguished arc to each path gives one cycle counted up to rotation. The recursive counter uses a bit mask of unused internal vertices, permitting the direct final edge and branching over all first internal vertices. At eleven vertices each count is bounded by the sum of ordered subsets of nine potential internal vertices, which is 986410. Every successful test is an exact strict integer comparison. The program exits immediately and prints adjacency masks if all single-edge tests fail.

Build and replay in this directory.

```sh
c++ -std=c++17 -O3 eleven-degree.cpp -o eleven-degree
./eleven-degree > eleven-degree-replay.txt
diff -u eleven-degree.txt eleven-degree-replay.txt
```

The [output](eleven-degree.txt) counts encodings and the first successful kind of test. The three entries in a score label refer to the first exceptional degree, nine common degrees, and the second exceptional degree, respectively.
