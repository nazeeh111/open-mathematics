# Two strip profiles and a changed magnet

These targets were chosen after the uniform critical strip tests in [the earlier forecast](../STRIP.md). We have not run the layered magnet transfer on these target systems. No fitting, target queries or regression enters the prediction script.

## Readings

At level $j$ use relative rates for up, down and remaining on the same level, respectively. The six triples are $(8,0,9),(5,6,3),(7,4,10),(3,9,4),(8,11,2),(6,5,9)$. Independently add a random sign times one on a vertical move or times two otherwise. Start at 1 and stop on first reaching $n+1$. Measure the mean cosine of $k$ times the horizontal displacement for $\cos k=l/(n+1)$, $1\le l\le n$, at $n=5,6$. The linear equations for those readings use exact rational arithmetic. Only the readings pass to the prediction script.

## Targets

Use infinite horizontal honeycomb strips in the coordinates of [the bridge experiment](strip-protocol.md). Rows are numbered from one at the bottom. Write $D_i=\sinh^2(2J_i)$ on the two sloping bonds in row $i$ and $V_i=\tanh^2(K_i)$ on the vertical bonds between rows $i$ and $i+1$. For the original model, at rates $(u,d,r)$ use $D_i=(d+2r)/u$ and $V_{i-1}=d/(d+2r)$ for $i>1$. Take positive couplings and zero field, with free boundaries.

- Original six layers.
- Shuffle the rows into order 4,1,6,2,5,3 and the seams into order 3,4,2,5,1.
- Keep the original row order and divide $V_3$ by four.
- Insert a second copy of row four after row four. Use a duplicate of seam two between the two copies. All other seams retain their order.

At the nine offsets $t=0,2,\ldots,16$ for even heights or $t=1,3,\ldots,17$ for odd heights, measure the spin product mean $S(t)$ between bottom position 0 and top position $t$. Also compute the covariance between the product of bottom spins at 0 and 2 and the product of top spins at $t$ and $t+2$. Its forecast uses $S(t)^2-S(t-2)S(t+2)$, the boundary Pfaffian rule. The independent measurement must insert all four spins and subtract the two same-side means multiplied together. It cannot use the two-point determinant to produce the four-spin answers.

## Scores

Record all 72 absolute discrepancies and report their maximum. The tolerance is $10^{-10}$ in absolute units, including covariance. The first test uses a direct spin-state transfer with $2^n$ states. The predicted values use the recovered polynomial recurrence and a Fourier sum over 4,096 points. Doubling that grid changed the predictions by less than $10^{-15}$. These are floating-point checks. Assess exact recovery of the eleven rational parameters separately.
