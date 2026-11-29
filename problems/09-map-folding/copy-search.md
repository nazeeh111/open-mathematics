# Synchronizing two betweenness tests

Two width-five [betweenness tests](betweenness.md), separated by one column, admit a fixed connector that synchronizes their terminal orders. Each test has two possible orders on terminals $A_0,A_2,A_4$ in its own coordinates. State $0$ means $A_4<A_2<A_0$, and state $1$ means $A_0<A_2<A_4$, with inequalities taken bottom to top.

## One-column connector

Place the tests in columns 0–4 and 6–10, leaving column 5 for the connector. A sign $+$ specifies that the first written endpoint is below the second, and $-$ specifies the reverse. The eight connector creases are in this order.

~~~text
A4 A5   A5 A6   A5 B5   B4 B5   B5 B6   B5 C5   C4 C5   C5 C6
~~~

Keeping both tests in their original orientation and assigning signs `---++--+` to the connector gives exactly states $00$ and $11$. The full assignments, written as comparison signs in increasing column order, are below. Along-row comparisons are written left to right. Between-row comparisons are written from upper row to lower row.

| Crease sequence | Equality, unchanged right test | Inequality, rotated right test |
| --- | --- | --- |
| Along $A$ | `-+-+---+-+` | `-+-+-----+` |
| Along $B$ | `-+-+++-+-+` | `-+-++--+-+` |
| Along $C$ | `-+++-+-+++` | `-+++++-+-+` |
| Between $A$ and $B$ | `-+-+---+-+-` | `-+-+--+--+-` |
| Between $B$ and $C$ | `+-++--+-++-` | `+-++-++-+-+` |

Two equality witnesses, listed bottom to top, are below. The first realizes $00$ and the second $11$.

~~~text
A1 A3 A7 A9 B9 C7 B7 C5 B3 C1 B1 B0 C0 B2 C2 C3 C4 B4 B5 B6 C6 B8 C8 C9 C10 B10 A10 A8 A6 A5 A4 A2 A0
A9 B9 C7 A7 B7 C5 A3 B3 C1 A1 B1 B0 A0 C0 B2 A2 C2 C3 C4 B4 B5 B6 A6 A5 A4 C6 B8 A8 C8 C9 C10 B10 A10
~~~

Rotating the right test by 180 degrees in the paper plane and using connector signs `---+-+++` gives exactly $01$ and $10$. Its right terminals in the original local order $A_0,A_2,A_4$ now occupy global cells $(C_{10},C_8,C_6)$.

## Exhaustive certificate

Every valid full order restricts to one of the three valid local orders in each test. The [checker](copy-search.py) enumerates those nine pairs. For each pair it extends the two known local orders, allowing the three connector cells in any position. It keeps a stack of open creases for each folded side. When placing a cell, every crease to an already placed cell must close the most recently opened crease on its side. A violation is equivalent to alternating crease endpoints. This enumerates all and only valid interleavings. With the connector fixed, the counts are as follows.

| Right test | Connector signs | $00$ | $01$ | $10$ | $11$ |
| --- | --- | ---: | ---: | ---: | ---: |
| Unchanged | `---++--+` | 1 | 0 | 0 | 2 |
| Rotated | `---+-+++` | 0 | 4 | 4 | 0 |

To search all connectors, the checker records the signs of each valid interleaving. Valid interleavings with the same connector signs give its complete state relation. The search considers all eight transformations of the right test obtained by independently reflecting rows, reflecting columns, and reversing the rank order. State names refer to the original local orders before applying the transformation. Among one-column connectors, the two displayed cases are the only relations consisting of exactly equal or exactly unequal states.

## Two-column connectors

The same search with two intermediate columns finds five equality relations when the right test reverses its rank order, and four inequality relations when it rotates and reverses its rank order. The table gives each connector as a decimal mask with bit 0 denoting the first crease. A 1 bit means $+$. The crease order runs row by row. In each row list the three along-row creases involving the connector, then, unless this is the last row, the two creases to the next row within the connector.

| Right test transformation | Relation in local states | Connector masks |
| --- | --- | --- |
| Rank reversal | $00,11$ | 564, 2656, 2846, 3892, 6196 |
| Rotation and rank reversal | $01,10$ | 414, 1460, 3574, 3888 |

## Relations on all three local stacks

The two increasing terminal orders in the [width-five test](betweenness.md) come from different full local stacks. Number the three stacks $0,1,2$ in the order displayed there. Classifying by those full stacks gives a $3\times3$ relation rather than a relation on the two terminal orientations. The census checks whether each connector gives the graph of a permutation of the three states, or its six-pair complement.

| Intermediate columns | Bijections between the local stack states | Complements of bijections |
| --- | --- | --- |
| 0 | None | None |
| 1 | Identity for the unchanged right test, mask 152 | None |
| 2 | Identity for the rank-reversed right test, masks 564, 2656, 2846, 6196 | None |

The bound covers all eight right-block transformations and every labeling of the intervening creases. For the one-column connector, the full-stack relation is exactly $\{(0,0),(1,1),(2,2)\}$.

## Obstruction to consecutive independent one-column joins

Call a join independent if every pair of binary terminal orientations extends to a valid stack. With one intervening column, the left test can be normalized to one of two cases by applying a row reflection or rank reversal to the whole instance. Both operations preserve independence and leave the column-reflection status of each test unchanged.

- If the left test is unchanged, the only independent joins use a right test with both spatial reflections and rank reversal. Their connector masks are 24, 31, 35, 36, 109, 182, 195, 196, 248, and 255. Each gives exactly $\{0,2\}\times\{0,2\}$ on the three local stacks, with numbering as in the preceding section.
- If the left test reflects its columns, none of the eight right transformations has an independent join.

Every independent one-column join therefore goes from a test with its columns unreflected to one with its columns reflected. Two such joins cannot be consecutive, since the shared test would need both column-reflection statuses. A four-test construction encoding binary states in order $a,b,a,b$, with all four assignments to $a,b$ feasible, would require every adjacent pair of tests to admit all four states upon restriction to its two tests and connector. This rules out that construction with one intervening column per boundary in this test family.

The connectors synchronize the binary orientation of this particular triple. They do not provide a way to copy the order of an arbitrary set of terminals or assign shared variables to arbitrary triples.

Run `python3 copy-search.py` to verify the one-column relations and print witnesses. Use `--two` to verify the nine two-column relations, or `--census 0` through `--census 2` for a full search over the corresponding connector width. Add `--full-states` to check relations on the three local stacks. Use `--independent` to verify the normalized one-column independence census.
