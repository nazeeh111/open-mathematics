# Six all-gap classifications for two agreement intervals

**Theorem.** Suppose the binary length is $2m$, $m=4ky+1$, $1\le k\le6$, $y$ odd and positive. An aperiodic Golay pair with normalized agreement set
$$ S=[0,m-y)\ \cup\ [m,m+y) $$
exists exactly for $(k,y)=(1,1),(3,1)$, at lengths 10 and 26. The restriction specifies the agreement set; other shapes at the same length are outside the assertion.

For $y=1$ this follows from the [near-interval classification](near-interval.md), including the two binary witnesses. For $y\ge3$, the [parity classification](two-intervals.md) determines the secondary selector up to exchange of colors. Write the two colored supports as $M=S\cap T$ and $N=S\setminus T$. The signed sparse rows on $M,N$ must have combined ordinary autocorrelation zero at every positive lag. We prove that no choice of signs works. All subscripts in the proof below are ordinary zero-padded indices.

## Local equations in the radius coordinate

Put $L=(4k+1)y$ and $D=(y-1)/2$. Let $e_i$ be 0 or 1 according to the sign at $i\in S$. At lag $h>0$, let $E_h$ be the edges whose endpoints lie in the same color. Then
$$ \sum_{(i,j)\in E_h}(e_i+e_j)=|E_h|/2\pmod2.$$
Indeed exactly half the edges must have opposite signs. The number of edges is even by the preceding selector test. Subtract the lag-$h+2$ equation from the lag-$h$ equation, for $1\le h\le L$. This operation preserves the system in both directions by descending induction, with equations above $L$ zero.

For each indicator $C=M,N$ take the integer difference $\delta_j=C_j-C_{j+2}$. Each nonzero difference toggles the variable at $j-h$ if that site belongs to $C$, and toggles the variable at $j+h+2$ if that site belongs to $C$. The constant on the right is half the sum of $\delta_j C_{j-h}$ over both colors and all $j$, reduced modulo two: that sum is exactly $|E_h|-|E_{h+2}|$. Counting only the first toggle for the integer constant is essential. Both toggles contribute to the variable side.

Represent a physical index uniquely as $jy+r$ (channel $2j$) or $jy-r$ (channel $2j+1$), where $0\le r\le D$, using the plus sign at zero. Use the same radius coordinate for $h$. Within each block $[jy,(j+1)y)$, for $1\le t<y$ either a color is absent or membership of $jy+t$ depends only on $j$ and the parity of $t$. The site $jy$ has a separately specified value. This follows directly from the first-half formula for $T$ and its mirror extension on the last run. Consequently all nonzero $\delta_j$ lie at indices $ay+s$ with $s\in\{-2,-1,0\}$, also allowing indices just outside the word. Their values depend on $a,s,k$ but are independent of odd $y\ge 3$. The distance to the nearest multiple of $y$ changes by at most two in either endpoint toggle. Thus each difference equation of radius $r$ involves only levels $r-2$ through $r+2$.

For $3\le r\le D-3$ the shifted radii $r+s$ for $|s|\le2$ all lie strictly between 0 and $D$. Each participating site keeps its side of the nearest multiple of $y$ independently of $y$, and its color depends on $r$ only through parity. The choices $h=ay\pm r$ in $[1,L]$ are likewise independent of $y$ in this range. For $r=0,1,2$ the same comparison may cross zero radius or a block endpoint, in a way determined by $r$ alone. For $r=D-2,D-1,D$ the possible midpoint crossings use $y=2D+1$; their signs, channel indices and parities are determined by $D-r$ and $D\bmod2$. For $y\ge13$ the two end ranges are disjoint and neither can cross the other end. Hence the three initial layers, two alternating interior layers and two possible sets of three terminal layers exhaust the templates symbolically. The program constructs these at $y=31,33$; it also compares the entire assembly with the concrete arrays for each odd $13\le y\le41$. The five smaller odd values $3,5,7,9,11$ are treated directly.

## Why the finite automaton covers all $y$

At level $r$, add its equations to those retained from earlier layers. Use Gaussian elimination over $\mathbb F_2$ with the smallest column as pivot, treating the constant separately. A constant one with no variables marks inconsistency. Remove pivots on the oldest level $r-2$: such a pivot can solve its own variable for any choice of the later free variables. Rows whose pivots remain after it contain no earlier variable. Row reduction from the largest remaining pivot down removes higher pivots from the lower pivot rows, giving a canonical affine system on the retained columns. Shift the radius origin by one. At the last step, a consistent remaining system has a solution since every pivot has a distinct variable.

After the three initial steps the interior transition therefore depends only on the present matrix and the parity of $r$. Equal states at two levels of the same parity have identical futures. Appending the terminal triple tests the corresponding odd $y=2(r+3)+1$ exactly. The first repeated state gives a genuine period; the executable stops with an error if no repeat appears within the given allowance. This accounts for the zero and nonzero parity predictions in the receipt, including the transient even when its length exceeds the three initial steps. Sign parity by itself admits infinitely many $y$ in some cases. The integer argument below handles the large ones.

## Equal signs forced by an interior window

Use a window of $W$ consecutive radii, with the interior template at offsets $2\le r\le W-3$, choosing the odd template at odd offsets. Put $b=2(4k+2)$ columns per radius. At a strictly interior radius there are $8k$ active channels. The plus-side block indices are $0,\ldots,4k-2$ and $4k$. The minus-side indices are $1,\ldots,4k-1$ and $4k+1$. Each side has $4k$ channels and the omitted strip is exactly the gap. The columns used in the proof are the sign bits at those sites.

For each $k$ the executable reduces the local system and writes each active sign bit as an affine form in independent free bits. It checks equality of the *entire affine forms*, including their constants, for offsets $i,i+P$ and $i+1,i+P+1$ in every active channel. These are implications for **every** signing in the window. The check verifies consistency of the local system, and $P$ is even with $i+P+1<W$. Translation by any even number of radii preserves the alternating interior equations.

Suppose now $y\ge4W+7$. The window can start at each even $s$ from 2 through $B=2\lfloor(D-W)/2\rfloor$. Its retained equations then lie within the true interior since $s+2\ge3$ and $s+W-3\le D-3$. Its two certified offsets give all the starting radii $i+2,\ldots,i+B+1$ for edges of lag $P$ on each channel. The equality for a minus-side channel uses the opposite orientation of the same ordinary lag. All these edges are distinct, and have the same color at both ends because $P$ is even and both sites stay strictly inside a half-block. Their $8k B$ signed products are all positive. Since $B\ge D-W-1$,
$$8k B\ \ge\ 8k(D-W-1)\ >\ (4ky+1)/2=m/2.$$
At any positive lag the total number of same-color edges is at most $|S|=m$. Consequently even making every other product negative cannot yield zero.

## Remaining finite sign spaces

The table gives the certified window $W$, anchor $i$, positive lag $P$, and the inclusive lower bound for the large-gap argument. The last two columns cover the odd $3\le y<4W+7$ that pass the affine sign-parity tests.

| $k$ | $W$ | $i$ | $P$ | Large-gap bound | Passing $y$ | Sign assignments |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 20 | 2 | 8 | 87 | 0 | 0 |
| 2 | 20 | 5 | 8 | 87 | 0 | 0 |
| 3 | 80 | 6 | 40 | 327 | 65 | 1,552 |
| 4 | 160 | 8 | 72 | 647 | 17 | 544 |
| 5 | 80 | 11 | 56 | 327 | 70 | 4,448 |
| 6 | 320 | 12 | 248 | 1,287 | 10 | 1,280 |

For each passing $y$ the full concrete equations are assembled again, with folded coordinates mapped bijectively to original occupied positions. Each free assignment is lifted to a sign mask by back substitution. At each lag exactly half the same-color edges must have the unequal-sign indicator one. This is an equality of integers; testing it at all positive lags is the original signed sparse complementarity criterion. All 7,824 assignments fail. This finite calculation and the explicit window implications are external to Lean.

Run the following with Python 3.10 or later from this folder. The first command regenerates the six JSON lines, including the affine dimensions, the periods, and the zero-hit lists. The second command compares that output to the archived receipt. [Window and integer verifier](two_interval_rigidity.py) · [Affine transfer](two_interval_signs.py) · [Receipt](certificates/two-interval-rigidity.jsonl)

~~~sh
python3 two_interval_rigidity.py 1 2 3 4 5 6 > two-interval-rigidity.local.jsonl
cmp two-interval-rigidity.local.jsonl certificates/two-interval-rigidity.jsonl
~~~

A second [finite sign verifier](two_interval_crosscheck.py) derives the equations directly from the same-color edges at each physical lag. It differences adjacent same-parity lag rows before relabelling, pivots on the lowest occupied column in reversed channel order, and checks each reconstructed assignment by integer edge counts. The [independent replay](certificates/two-interval-crosscheck.txt) reproduced all 162 dimensions and rejected all 7,824 assignments. Its inputs are the gap and dimension lists from the receipt. The affine transfer above supplies coverage of gaps omitted from those lists.

~~~sh
python3 two_interval_crosscheck.py
~~~
