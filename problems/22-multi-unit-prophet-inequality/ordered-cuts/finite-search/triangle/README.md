# Complete adjacent-horizon triangle through 16 draws

For every $1\le k\le T\le16$,
$$
\operatorname{val}(k,T+1)<\operatorname{val}(k,T).
$$
Thus a violation of the adjacent-horizon conjecture would require a shorter horizon of at least 17.

## Coverage

The 136 pairs are partitioned as follows. Each row excludes the pairs already assigned above it.

| Pairs | Count | Evidence |
| --- | ---: | --- |
| $k=1$ | 16 | [Single-selection theorem](../../../single-unit.md) |
| $T=k$ | 15 | [Endpoint comparison](../../../coupling/README.md#endpoint-pairs) |
| $T=k+1$ | 14 | [First interior diagonal](../../../README.md) |
| $T=k+2$ | 13 | [Second interior diagonal](../../../near-capacity/three-rejections/README.md) |
| $k=2$, $T=5,6$ | 2 | [Exact five-, six-, and seven-draw intervals](../../six-and-seven/README.md) |
| All remaining pairs | 76 | [Compressed exact certificate archive](certificates.json.gz) |
| **Total** | **136** | **60 previous results and 76 archived comparisons** |

The archive contains 88 individual horizon games. The verifier reconstructs the expected keys from the coverage rules and rejects missing, duplicate, or extraneous games. It replays each rational primal and dual certificate with the [finite-search checker](../README.md), then compares the shorter lower bound with the longer upper bound. It reports overlaps and detects any strict reversal certified by the submitted intervals. The smallest archived decrease is at least $0.000286805788$, at capacity two from nine to ten draws.

## Replay and regenerate

From this directory, run:

~~~sh
python3 verify.py
~~~

Replay uses only the Python standard library. On the project host it took 2.47 seconds, and the compressed archive occupies 53,803 bytes.

To regenerate, install NumPy and SciPy and run:

~~~sh
OPENBLAS_NUM_THREADS=1 python3 generate.py --jobs 2
python3 verify.py
~~~

The generator solves a coarse problem for each required game and refines solely the games incident to unresolved comparisons. The archived run refined eight games and took 28.44 seconds with two workers. Different solvers can produce different rational witnesses. The exact replay establishes the comparisons independently of the discovery process.
