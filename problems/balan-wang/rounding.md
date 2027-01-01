# The same 47 rounded readings from two distant signals

For this [24-dimensional sensor array](dispersion/large/mod-24.json), two signals in the unit ball give the **same 47 codes at 22 bits per sensor**. Their Euclidean distance, even after choosing the better overall sign, is greater than **1.3617**. Every deterministic decoder has error greater than **0.68085** on at least one of them.

Use the 47 centered power rows in the file, each divided by its Euclidean length. A sensor reports the absolute inner product of its unit row with the signal. Round each reading in $[0,1]$ to the nearest of $2^b$ equally spaced levels, endpoints included. Equivalently, for $L_b=2^b-1$, return the integer $\lfloor L_b z+1/2\rfloor$ on reading $z$. This is a mathematical model of uniform amplitude quantization. It assumes no additional noise.

## Check every reading

~~~sh
python3 -B -O figures/rounding.py
python3 -B -O figures/rounding.py --json
~~~

The [checker](figures/rounding.py) uses integers and fractions. The JSON includes the two integer vectors, their common squared scale, the readings truncated to twelve decimals and all codes at bit depths 1 through 30. Multiply each vector by the square root of the squared scale. The code comparisons use exact squares throughout.

## Construct the signals

Let $x_0,y_0$ be the two integer vectors in the [original witness](pairs/witness/mod-24-1-omega.json). Put $v=x_0+y_0$ and $h=x_0-y_0$. Let $r$ be the unnormalized seventeenth row. With these integer data put

$$
a=|r v|,\quad b=|r h|,\quad J=1{,}826{,}000,\quad L=2^{22}-1.
$$

Both $a$ and $b$ are positive. Use the two signals

$$
x_\pm=\frac{\|r\|_2}{L}\left(\frac{J}{a}v\ \pm\ \frac{1023}{2048 b}h\right).
$$

At each other sensor one of $v,h$ has zero inner product, so the magnitudes agree. At sensor 17 the two readings, multiplied by $L$, are exactly

$$
J-\frac{1023}{2048},\qquad J+\frac{1023}{2048}.
$$

Both round to $J$. The two signal lengths are below one and their squared distance up to sign is above $(1.3617)^2$ by the integer comparisons in the checker. The triangle inequality for distance up to sign now gives the decoder lower bound. A decoder sees one code vector and must give the same answer on both inputs.

The same pair gives identical codes at each depth from 1 to 22 and distinct codes at 23 through 30. The checker tests each depth separately because these grids need not be nested. Distinguishing the pair at 23 bits does not guarantee recovery of other signals. The example concerns this one array at unit row lengths. It does not establish the universal exponential conjecture, a typical error rate or performance of a physical instrument.
