# Numerical search in the rank-six ternary eigenspace

Use the [explicit rank-six ternary code](trit_six.md). For ternary physical labels y and two-trit logical labels j its orthonormal basis has entries $\omega^{q_G(y)+j\cdot Hy}/81$, with $q_G(y)=\sum_{a<b}G_{ab}y_a y_b$. The search variable V is a complex 256-by-9 isometry into the eight qubits. The normalized joint state has coefficients $\sum_j V_{xj}\omega^{q_G(y)+j\cdot Hy}/243$.

For each balanced cut S, reshape V into $X_{a,b,j}$ where a and b are the four-bit words on S and its complement. For each of the nine supported logical labels $(h,v)$ form $Y_{a,b,j}=X_{a,b,j-v}\omega^{-(j-v)\cdot h}$ and $M=YX^\dagger$, using $(b,j)$ as the column index. Expanding the physical marginal in the orthogonal ternary Weyl basis gives
$$
1296\operatorname{Tr}(\rho_S^2)-1=\frac{16}{81}\sum_{(h,v)}\|M\|_F^2-1.
$$
Only these nine Weyls contribute, since nonnormalizing errors have zero compression and no nonidentity stabilizer lies on S. Weyl representative phases cancel in the squared norms. In the sum the adjoints occur with equal weights. The real gradient of the residual with respect to X is therefore $64\sum M^\dagger Y/81$. The program checks it against a central difference and checks the residual of the first cut independently by a dense physical partial trace.

The first run minimizes the sum of residuals over 35 complementary cut pairs. The second minimizes the smooth maximum $35\log(\sum_S e^{75R_S}/35)/75$. Both use projected conjugate gradients, QR retraction and backtracking. With NumPy, run from the problem directory:

```sh
python3 trit_opt.py --seed 25 --steps 180 --save /tmp/ame25-trit-mean.npy
python3 trit_opt.py --load /tmp/ame25-trit-mean.npy --temperature 75 --steps 240 --export /tmp/ame25-trit-coefficients.txt
```

| Stage | Sum of residuals (35 cuts) | Largest residual |
|---|---:|---:|
| Initial isometry | 34.024521 | 1.005982 |
| Mean-objective endpoint | 18.153290 | 0.576691 |
| Smooth-maximum endpoint | 18.127489 | 0.521044 |

At the first initialization the selected gradient coordinate was 1.6477378964 analytically and 1.6477378892 numerically. The smooth-maximum coordinate check gave −0.8534473636 and −0.8534473661. The final direct physical evaluation for sites 0 through 3 gave 0.5187934738. The minimum residual over all 70 cuts was 0.5106680195. All cut pairs agreed to numerical tolerance.

The [fixed coefficient table](trit_opt_coefficients.txt) rounds the endpoint to Eisenstein integers at scale 1000. Each row corresponds to a big-endian eight-bit word. Its 18 integer columns give pairs $(a_j,b_j)$ encoding $a_j+b_j\omega$, with $j=3j_0+j_1$. Reproduction of the floating trajectory can depend on the numerical library. The integer table defines the candidate independently of the search. Rounding requires renormalization by the Frobenius norm of the resulting matrix. The numerical optimization did not reach zero residual.
