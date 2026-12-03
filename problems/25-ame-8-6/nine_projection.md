# Postselection from the nine-party phase tensor

No choice of a site or a nonzero complex measurement vector on that site turns Kitamura's AME(9,6) into an AME(8,6). This remains true if the eight retained sites also undergo arbitrary local linear filters. The proof tests the specific published nine-party tensor. [Kitamura's construction and formalization](https://github.com/KitaKen1/ame-9-6-lean/tree/500ee827dffbeed9bb2ed502adcd6690943a7463)

## Linear equations for a one-site effect

Let j be the measured site, S a four-site subset of the remaining eight, and T its remaining four-site complement. Write the parent amplitudes as $6^{-9/2}F(a,u,t)$ with $|F|=1$, where a, u and t are the labels on j, S and T. For two distinct internal words u and v form the matrix
$$
D_{ab}(u,v)=\sum_t F(a,u,t)\overline{F(b,v,t)}.
$$
Contraction of the parent against an effect E on j produces off-diagonal entries on S proportional to $\sum_{ab}E_{ba}D_{ab}$. Hence all of these entries must vanish. The identity is a solution since the parent is four-uniform. For **each of the nine sites** the constraint matrices span a 35-dimensional complex space. The linear kernel thus consists precisely of scalar effects. No nonzero rank-one effect belongs to it. This already decides all pure one-site postselections, without any assumption on the measurement phases.

## Rank certificate

The phase is $(-1)^{q_G(x)}\omega^{q_C(y)+x^tBy+q_H(x)}$, with $a_i=3x_i+y_i$ and $q_M(z)=\sum_{i<k}M_{ik}z_i z_k$. The verifier transcribes the four matrices from [Data.lean at the pinned revision](https://github.com/KitaKen1/ame-9-6-lean/blob/500ee827dffbeed9bb2ed502adcd6690943a7463/lean/AME96/Data.lean), SHA-256 `4306ade27cfe3464d086793dab96eb24814e5eef6173d1ec93eb94cc47a1719d`. All unnormalized entries lie in the sixth cyclotomic integer ring. Reduce it modulo seven by sending the primitive sixth root to 3. This sends $-1$ to 6 and $\omega$ to 2. Any 35-by-35 minor nonzero after reduction is nonzero over the complex numbers under the original embedding.

Each line of the [certificate](nine_projection_rows.txt) specifies the measured site, four ordered retained indices, and four digits each for u and v. There are 35 rows per site. The [direct verifier](nine_projection_direct.py) evaluates the full nine-site quadratic polynomial and sums over all 1,296 labels of T for each entry. It checks zero trace and rank 35 over the prime field. The [search verifier](nine_projection.cpp) factors the same sums because terms internal to T cancel. It suppresses a nonzero phase depending only on u and v and finds full rank on all sites as well. Only the fixed certificate is needed for replay.

## Additional local filters

For every normalized rank-one outcome the probability is 1/6, and the resulting pure state w on eight sites has maximally mixed three-site marginals by four-uniformity of the parent. In particular it has maximally mixed single-site marginals. Suppose some product of eight linear filters takes w to an AME after normalization. Each filter must be invertible, since the final single-site marginals have full rank. Removing final local unitaries and scalar factors using polar decomposition leaves a filter $e^H$, with H the sum of traceless Hermitian single-site operators. Put $f(t)=\|e^{tH}w\|^2$. Both endpoint derivatives vanish since the states at t=0 and t=1 have maximally mixed single-site marginals. But $f''(t)=4\|He^{tH}w\|^2$, so Hw=0. Thus the filters only change w by local unitaries and overall scale. This contradicts the rank certificate for w.

## Average over measurement vectors

There is a separate consistency check for any nine-party AME parent. Let S be any four of the retained sites and choose a Haar-random unit measurement vector on j. Every outcome has probability 1/6. Averaging the normalized conditional purity gives
$$
\mathbb E\operatorname{Tr}(\rho_S^2)=\tfrac67\left(\operatorname{Tr}(\rho_{S,\mathrm{parent}}^2)+\operatorname{Tr}(\rho_{Sj,\mathrm{parent}}^2)\right)=1/756.
$$
Indeed the two-copy average of a rank-one projector on j is $(I+F_j)/42$, where F swaps the two copies. Normalization contributes 36, and inserting the swap on S yields the two purities. Both are 1/1296, the latter by complementarity. The mean exceeds the target 1/1296. Exclusion of every individual measurement vector in the Kitamura family requires the rank certificate above.

## Replay

From the problem directory, run the direct test with NumPy or compile the independent factored test.

```sh
python3 nine_projection_direct.py
c++ -O3 -std=c++17 nine_projection.cpp -o /tmp/ame25-nine-projection
/tmp/ame25-nine-projection
```

The search executable accepts `--rows` to emit a valid certificate. Another standard-library shuffle implementation can select different independent rows. The checked-in certificate has no random dependency.
