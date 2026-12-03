# Three draws and two selections

For every i.i.d. nonnegative reward law with a finite, positive prophet value, the optimal online value is at least $583/625$ of the prophet value.

Write each draw as the decreasing quantile of an independent uniform rank $U_t$ on $[0,1]$, with the best ranks closest to zero. For a distribution with atoms, the policy samples uniformly within the rank interval corresponding to the observed reward. This uses only independent policy randomness and the observed draw.

Select draw 1 if $U_1\le a=63/100$. If draw 1 was skipped, select draw 2 unconditionally. Otherwise select draw 2 if $U_2\le b=8/25$. Select draw 3 whenever capacity remains.

Fix a reward level $y$, and let $x=\Pr(X>y)$. The ranks corresponding to rewards above $y$ form an interval of length $x$ starting at zero. The expected counts of selected rewards above $y$ from draws 1, 2 and 3 are respectively
$$
\min(a,x),\qquad (1-a)x+a\min(b,x),\qquad (1-ab)x.
$$
The offline expected count above $y$ is $3x-x^3$, since the prophet takes all such items except for one when all three exceed the level. In particular, the same policy is used for every level.

Put $r=583/625$. The difference between the online count and $r$ times the offline count is a cubic of the form $rx^3+sx+t$ on each of $[0,b]$, $[b,a]$ and $[a,1]$. The replay in `lower.py` splits each of these three intervals into 32 equal subintervals. For a subinterval $[l,h]$ and cubic $p$, the four cubic Bernstein coefficients are
$$
p(l),\qquad p(l)+(h-l)p'(l)/3,\qquad
p(h)-(h-l)p'(h)/3,\qquad p(h).
$$
These follow by matching the two endpoint values and derivatives. The Bernstein basis is nonnegative on the subinterval, so nonnegative coefficients imply $p(x)\ge0$ throughout. The exact minima over the coefficients on the three respective pieces are $0$, $7409407/3200000000$ and $342404683/153600000000$. Integrating the count inequality over $y\ge0$ gives the value inequality by the layer-cake representation. The optimal online policy achieves at least the value of this rank policy.

The witness was selected by a 10,000-candidate numerical search over the two thresholds on the grid $\{1/100,2/100,\ldots,1\}^2$, minimizing the count ratio within each piece by checking its endpoints and its stationary point when present. Only the displayed rational witness enters the proof.

In the Lean replay, endpoints use denominator 3200 and the cubic, linear and constant coefficients use denominator 10000. Multiplying every Bernstein coefficient by the common positive factor $3\cdot10000\cdot3200^3$ gives the integer form in the theorem. The theorem checks all 384 scaled coefficients across the 96 subintervals. The probability and integration arguments are given above.

```sh
python3 lower.py
nstack-extra lean +leanprover/lean4:v4.19.0 Lower.lean
```
