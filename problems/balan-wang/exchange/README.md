# Optimal harmonic weights

Run in the problem directory or in the ancillary directory of the source archive with Python 3.11 or later. Only the standard library is needed.

```sh
python3 -B -O exchange/weights.py 19 10 --digits 16
python3 -B -O exchange/realize.py 19 10 infinity
python3 -B -O exchange/realize.py 19 10 2
python3 -B -O -m unittest discover -s exchange
```

Each pair of integers in the weight record denotes a closed interval after division by `den`. The arrays give individual weights in increasing frequency order from $-(m-1)/2$ to $(m-1)/2$. The scalar intervals enclose the scores of the exact harmonic designs with the corresponding weights. The maximum of $\tau_\infty$ on positive arrays is exact for all sizes. For $\tau_2$ the optimum is in the harmonic column space, and also on the whole positive class when $n-m$ is odd or two. The restriction to positive arrays is essential in drawing conclusions about all designs.

The program brackets $x=2\cos(\pi/(2n))$ using the largest zero of $P_n$, where $P_0=2$, $P_1=x$ and $P_{j+1}=xP_j-P_{j-1}$. Indeed $P_j(2\cos t)=2\cos(jt)$. The rational initial left endpoint $2-4/n^2$ is strictly between $2\cos(\pi/n)$ and $2\cos(\pi/(2n))$ by the sine chord and tangent bounds. Each $P_j$, $1\le j\le n$, increases on this initial interval up to 2. Integer recurrence with denominators cleared therefore encloses all chord lengths. Products of positive endpoints give enclosures of the absolute interpolation coefficients $c_i$ at the antipode and $|C_{ji}|$ at the exterior sites.

The reciprocals of the one- and two-norms of $c$ give the two scores. For the uniform criterion normalize $c$ to sum one. For the Euclidean weights normalize the row sums of $I+|C|^\top|C|$, where the absolute values are entrywise. This is the weight formula in the paper because the signed inverse Gram has those entries up to a common factor. The bounds use integer square roots and outward rounding. Increase `--digits` if the score is too small for a positive lower endpoint.

The CSV generator uses the central weight, if present, followed by cosine and sine pairs in increasing positive frequency. It uses floating point. The analytic enclosures apply before physical implementation or numerical rounding. To certify integer directions after rounding, use the separate block and channel checkers in the project.
