# The rational order-nine case at distance eight

Suppose a length-333 Legendre pair differs at exactly eight sites in the chosen alignment. Form the signed disagreement word X by halving the difference of the two words. At a disagreement, X is the sign of the first word. The common sign word Y is their half-sum. For this calculation we assume that the squared magnitude at a primitive ninth root is rational for at least one of the two words, X or Y.

Of the 10,560 signed placements in this case, the two arithmetic tests exclude 10,164. Exactly 396 are left on the list. Three placements at a time are related by a permutation of the indices, leaving **132 representatives**. A representative records eight sites and their signs. The existence question is open. No completion by the other 325 signs has been found.

## Reproduce

Run in this directory with Python 3.11 or later, using the standard library and enabled assertions.

```sh
python3 -B exception.py
python3 -B measure.py
python3 -B decode.py 10 6 5
python3 -B decode.py 10 6 5 10 7 7
```

The source bundle includes the small helper modules from the earlier papers. A checkout imports those modules directly from [eight](../../eight/anc/) and [opposite](../../opposite/anc/). The fourteen column profiles and the rational nine-row patterns are inputs proved in the [eight-disagreement paper](../../eight/paper.pdf). These programs check the further reductions, signs and arithmetic, without running the earlier column classification.

| Step | Signed placements | Up to the remaining row action |
|---|---:|---:|
| Initial list | 10,560 | 3,520 |
| After order 111 | 696 | 232 |
| After order 333 | 396 | 132 |

### Checking the exclusions

* `order111.json.xz` gives 171 exclusions from the 184 distinct projections. Among them 140 use a coprime divisor, 21 use the norm to the Eisenstein integers and ten use the unramified character at conductor 37. The recorded 275 Lucas and 33 elliptic primality proofs are checked before use.
* `order333.json.xz` gives 100 further obstructions. The checker recovers the eight positions of each full-length word, constructs a primitive root modulo the square of a prime, and recomputes the power. For six cases it uses degree six over the prime 11. For the other 94 it uses degree two.
* `remaining.json` contains the exact complement of these exclusions. Each entry gives a zero-based index in `ninth.classes()` and an alternating list of index and sign. All indices begin at zero. Expand a representative by applying $j\mapsto7+112(j-7)$ modulo 333 zero, one and two times. This leaves the column and the residue modulo three unchanged. `exception.py` generates the original list again and compares the whole remainder.

### Reading a placement

Work over the field with eleven elements and let $s$ satisfy $s^3+7s^2+2s+2=0$. A reading $(a,b,c)$ represents $a+bs+cs^2$. For a root $z$ of order 333 with $z+1/z=s$, the reading at frequency $h$ is $X(z^h)X(z^{-h})$. This is a field calculation on the signed disagreement word.

Start at frequency one. The decoder uses that value to choose frequency two or four. The example above starts from $(10,6,5)$ and gives eight candidates. The reading $(10,7,7)$ at frequency two leaves the following signs, up to translation, reflection and an overall sign.

| Sign | Sites |
|---|---|
| +1 | 1, 74, 185, 296 |
| −1 | 18, 93, 94, 276 |

`measure.py` restores all 108 index scalings up to reversal. It checks the ranks and the number of readings needed on the initial list, the intermediate list and the final 14,256 possibilities. The optimality claims concern these explicit lists. A genuine solution would be in the final list under the stated hypotheses. Whether any entry works is a separate problem.

### What is missing

For a surviving X, set Y to zero on its eight nonzero positions. The other entries of Y must be signs with sum one. At every nonzero shift $t$ require $C_Y(t)=-1-C_X(t)$, where $C$ is periodic autocorrelation. If this succeeds, the two answers are $Y+X$ and $Y-X$. Both signs, sums and all 332 shifts must be checked. Even a complete exclusion here would leave the other order-nine powers and larger distances to be treated.
