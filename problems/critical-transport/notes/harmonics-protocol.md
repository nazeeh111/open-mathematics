# How much does a polymer remember about a lattice?

We have a specific prediction about tiny differences between crossing masses on four new geometries. This experiment tests how microscopic information disappears once the perpendicular heights agree. No masses for these four geometries have been evaluated yet. The regular, square and previously specified mixed-strip results are known. A separate regular-strip projection calculation has passed height 64.

## Geometry

Use the [rhombic walk of the angle experiment](angle-mass-protocol.md) with the same weights and conventions. Write $t=2\sin(\varphi)/\sqrt3$ for the perpendicular height of a row. Use the angle in $[60^\circ,90^\circ]$ corresponding to the specified $t$. Use $N=16,32,64$ rows. For each $j=0,2,3,4$, alternate

$$t=\frac{68-j}{64},\qquad t=\frac{68+j}{64}.$$

Write $B_j$ locally for the free-end crossing mass of this stack and $D_j=B_j-B_0$. Every stack has physical height $17N/16$. The subscripts here indicate the variation of the angles, not the number of rows. Compute by the [flat-row polynomial derivative](../src/angle_mass.py), with sufficient extra precision. Check by a separate positive transfer at small even sizes.

## Predictions made before measuring these strips

1. The relative difference $|D_4|/B_0$ is below $4/N^4$ at 64 rows. Our proposed theorem gives an upper bound with an arbitrarily small loss in this exponent. To test whether the leading term is really present, also estimate the exponent from the measured relative differences at 32 and 64. Our guess is between 3.5 and 4.5.
2. Using the two extreme geometries, predict $D_2=(1289/5168)D_4$ to within **1% of $|D_2|$** at 64 rows. This uses the fifth harmonic.
3. Using those two and the actual $D_2$, predict a third difference by
$$
D_3=\frac{89767925}{383202304}D_4+\frac{1849757}{1408832}D_2
$$
to within **0.1% of $|D_3|$** at 64 rows. This uses the fifth and seventh harmonics.

These are predictions of differences at equal physical height. The expressions on the right are conditional forecasts, using the indicated measurements of other strips at the very same size. No constants are estimated by regression. If an interval cannot decide a target, mark it unresolved. Report every trial and do not assign independent significance to algebraically related checks.

## Where the coefficients come from

In a transform of the positive strip functional, each row gives two factors. Near the end of the imaginary diameter their log sum is an odd series in a common local coordinate. Odd harmonics divisible by three cancel within each row. The linear contribution fixes the physical height. The next two possible independent sums reduce, up to known factors, to sums of

$$5t-15t^3+9t^5,\qquad 7t-42t^3+63t^5-27t^7.$$

Take row means, subtract their values at $j=0$, and match one or both coordinates. These linear equations give the rational coefficients above. We expect suppression by four powers of the strip size when heights agree, then two more powers after matching the fifth harmonic, then another two after matching the seventh. These claims concern absolute errors relative to the common scale. They imply no positive lower bound on the differences or a numerical tolerance at 64 rows. The extra cancellation and limiting arguments are research in progress.
