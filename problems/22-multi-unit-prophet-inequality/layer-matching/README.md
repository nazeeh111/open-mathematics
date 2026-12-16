# When does matching the prophet at every reward level compare online values?

[Paper](layers.pdf) · [LaTeX](layers.tex) · [Self-contained source package](arxiv.tar.gz) · [Verification](review.md) · [Formal proof for matched laws](formal/) · [Comparison of the infima](../monotonicity/)

Let $1\le k\le n<N$. Starting with a known law $F$ at $n$ draws, change each tail probability $p$ to the unique $p'$ with

$$
 \mathbb E\min(k,\operatorname{Bin}(N,p'))=
 \mathbb E\min(k,\operatorname{Bin}(n,p)).
$$

This gives a law $F'$ with the same expected top-$k$ sum. Does the optimal online reward weakly decrease for every starting law?

**Theorem 1.1.** This holds exactly when $n=k$, or when $k=1$ and $n$ divides $N$. For every other triple, three reward values suffice to make the optimal ratio increase under the change. In particular the comparison fails at **every adjacent pair** with $n>k$. With two or fewer values the online policy can always match the prophet.

**Theorem 1.2.** For $0<s\le1/(12k)$ put masses $s^2,s-s^2,1-s$ at $0,1,1+11ks^2/10$. With this law held fixed, the ratio strictly increases at every step from $n\ge k+1$. The distance from one contracts by at least a factor of ten. The same family gives all the failures of layer matching for sufficiently small $s$ depending on the triple.

**Regret.** Write $\lambda=(N-k+1)/(n-k+1)$. If $\lambda$ is nonintegral the quotient of the longer and shorter regrets can approach zero. When $\lambda$ is integral, Theorem 5.3 gives the exact limiting quotient for this family. A decision on an initial string of low offers changes the leading term.

The [solution of ORdős 58](../monotonicity/monotonicity.pdf) takes separate infima over laws. Selecting one particular law for each horizon by preserving expected level counts imposes a stronger constraint. The examples here do not give an increase of the infima.

The [formal supplement](formal/) proves the classification over pairs of matched laws and the contraction for the fixed law at every stated parameter. The three-point witnesses in the classification may use different premiums for different triples. The article also treats the transformation of a given law, the common family of witnesses, asymptotic regret and approximation by absolutely continuous laws.

## Reproduce the comparisons

Use Python 3.8 or later. These commands require only the standard library.

```sh
python3 -I -B anc/certify.py
python3 -I -B anc/independent.py
python3 -I -B anc/certify.py 2 3 5
python3 -I -B audit/regression.py
```

For a single triple, pass the three integers $k,n,N$ in that order to [certify.py](anc/certify.py). The [example](verified/example.txt) includes both enclosures and the resulting margin. The calculation is intended for moderate inputs. A separate [comparison-law program](anc/independent.py) bypasses the inversion step entirely. The [readings and checks](review.md) give the verification scope.

To build the [preprint](layers.pdf), extract [arxiv.tar.gz](arxiv.tar.gz) into a fresh directory and run `pdflatex -no-shell-escape layers.tex` three times. Both certificate scripts are in the archive. Regenerate it from this directory with `python3 -I -B audit/package.py /path/to/new.tar.gz`.
