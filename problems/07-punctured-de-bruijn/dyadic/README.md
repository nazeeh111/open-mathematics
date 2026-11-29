# Doubling in window coordinates

Let $N=2^n-1$. A normalized cycle satisfies $s_{2i}=s_i$ for all indices modulo $N$. The multiplier theorem gives this normalization by rotation under the ideal-autocorrelation hypothesis. Write $W_i=(s_i,\ldots,s_{i+n-1})$. If the windows exhaust the nonzero vectors, define $T(W_i)=W_{i+1}$ and $S(W_i)=W_{2i}$, and fix the zero vector under both permutations. Then
$$
STS^{-1}=T^2,\qquad S^n=1.
$$
The inverse doubling permutation $D=S^{-1}$ has coordinates
$$
D(W_i)_j=s_{i+2j}\quad(0\le j<n),
$$
because $s_{2^{-1}i+j}=s_{2(2^{-1}i+j)}$.

## Linearity criteria

For $n\ge2$, the single coordinate $D_j$ with $j=\lceil n/2\rceil$ suffices to detect linearity. If it is linear in the window, then $s_{i+2j}$ is a binary linear combination of $s_i,\dots,s_{i+n-1}$ for all $i$, giving linear complexity $L\le 2j\le n+1$. The [span complexity bound](../theory.md) then forces an m-sequence. For a normalized m-sequence every shifted coordinate is a linear function of the window.

Let $V$ be the vector space of linear forms on the window. The coordinate functions with $2j<n$ already belong to $V$. The classes of the coordinates with $n\le2j<L$ are linearly independent modulo $V$. Any dependence would give a recurrence at the largest index $2j$ used, contradicting the definition of $L$. In particular, at every prime-power order a normalized nonlinear span cycle has exactly $\lfloor n/2\rfloor$ independent coordinate classes for $D$ modulo $V$, by the prime-power span bound $L\ge2n$. An order-eleven counterexample would therefore have five independent nonlinear coordinate classes in its inverse doubling permutation.

## Doubling and span do not imply ideal autocorrelation

Enumerating all doubling-invariant cycles through order seven gives the following counts.

| Order | Doubling orbits | Span cycles | Ideal span cycles |
| ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 1 |
| 2 | 2 | 1 | 1 |
| 3 | 3 | 2 | 2 |
| 4 | 5 | 2 | 2 |
| 5 | 7 | 6 | 6 |
| 6 | 13 | 6 | 6 |
| 7 | 19 | 20 | 18 |

The two order-seven failures are reversals of one another, with indices reflected by $i\mapsto-i$. Both have correlation $3$ at lag $9$, and both fail ideal autocorrelation at 56 lags. The exact sequences are in [results.json](results.json). The checker enumerates every assignment of bits to doubling orbits. It discards weights other than $2^{n-1}$, then checks every cyclic window and every correlation lag for surviving cycles.

From this directory, run the following to replay the result.

    python3 check.py | diff -u results.json -

A proof of the conjecture using doubling in window coordinates requires autocorrelation information beyond the multiplier normalization.

Golomb had already constructed nonlinear span sequences constant on doubling cosets. Gong’s Example 2 describes the primitive-trinomial construction and its linear complexity. The order-seven replay here records the exact population and first failing lag. [Gong, *Randomness and Representation of Span n Sequences*](https://citeseerx.ist.psu.edu/document?doi=a22be4320ee12f679b2d898f6ced86c0273b1266&repid=rep1&type=pdf).
