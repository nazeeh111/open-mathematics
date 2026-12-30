# The last tile on a board of height $15b-7$

Take $b=19d+2,\ W=Qb-30,\ H=15b-7$, where $d\ge3,\ Q\ge128,\ Q\equiv14\pmod{19}$. The short tile side is 19. The optimum is

$$
 N-1=\left\lfloor\frac{WH}{19b}\right\rfloor-1.
$$

The 26 grids in [CentralPlan.lean](CentralPlan.lean) attain this count. The exclusion below uses one inexpensive cover of the peaks. It is a variant of the simultaneous-path argument in [Central hits](../central-hits.pdf).

## Why the extra tile fails

**Sample the columns.** Floor the real coordinates. Take every $b$th column as one sample. The last 30 samples are special. The rest are ordinary. At the proposed count $N$, [CentralUpper.lean](CentralUpper.lean) gives parameters $2u+v+m=5,\ v\ge1$. At most $m$ samples are exceptional. In each remaining sample the sums of two nonnegative column counts $A,J$ are $u,v$ on ordinary samples and $u+4,v-1$ on special ones. A peak is a clean column with $J=1$. All other clean columns have $J=0$ and meet at most two vertical tiles.

**Choose one layer.** Delete exceptional columns and take each consecutive block of peaks. A peak meets $11-A$ vertical tiles. Add $A$ labels there so that each label covers an interval of the block. This uses the order of horizontal starts. If $j$ is the cumulative peak count in the sample, a label has value $4j+r$, with $r$ the ordinal of this unit of $A$ in the sample. Disallow $4j+r$ for $1\le j\le v,\ 1\le r\le u$. This removes at most $uv$ labels and leaves only special samples with ordinals $u+1,\ldots,4$. Disallow the vertical tiles touching any clean nonpeak. At most four such tiles visit the block, since they must meet one of the two neighboring nonpeaks.

The elevenfold interval cover splits into eleven exact covers. Extend one layer to successive peaks. When its previous interval ends, equal multiplicities guarantee an interval starting at the next peak. Delete the layer and repeat. At least $f=7-uv$ layers survive the exclusions. Give each surviving label a cost of one per column it covers at residues $b-19,\ldots,b-12$. Select a cheapest surviving layer independently in each block. Its total cost $C$ satisfies $fC\le8(4-u)$, because the ordinals in each sample are distinct. [BlockCut.lean](BlockCut.lean) proves the selection by averaging with a penalty for forbidden intervals.

**Walk on the residue circle.** Project each chosen tile to a forward arc of length 19, and each selected label to unit arcs at its columns. Their total clean coverage is $v$ on ordinary residues and $v-1$ on special ones. Allow moves both ways across each exceptional unit. Starting from 0 we can reach $b-30$. Indeed the indicator of reachable vertices never decreases along an arc and stays constant across exceptional units. Summing its change over the arcs gives the indicator at $b-30$ minus the indicator at 0, by telescoping the two clean coverages.

Take a simple such path. Fix one clean ordinary residue $r$. Start an integer at zero, add one on each forward unit, subtract one on each backward unit and subtract two on each physical crossing of $r$. At vertex $p$ the integer is congruent to $p-2[p>r]$ modulo 19, since $b\equiv2\pmod{19}$. At $b-30$ its residue is 8. It is at least $-m-2v\ge-10$, so it must reach eight. Each increase from level 0 through level 7 uses an exceptional unit or a special unit at one of the eight charged residues. A simple path reuses no exceptional unit. Hence $C\ge8-m$. This implies $v\ge2$, because at $v=1$ all clean special samples are empty of peaks. For every $2u+v+m=5$ with $v\ge2$, we have $f(8-m)>8(4-u)$, a contradiction.

## Verification scope

[PeakOptimal.lean](PeakOptimal.lean) proves the conclusion with arbitrary real starting coordinates and independent rotations. `original_iff` allows both tile orders, either board orientation and common scaling with unused wall remainders. `requested_exact` proves for every count $n$ that a $2\,860\,598\,462\,502$ by $411\,563$ pallet admits $n$ tiles of sides 19 and $27\,438$ exactly when $n\le 2\,258\,328\,796\,832$. This family is a proper subcase of the variable short-side theorem. Unrestricted binary pallet loading remains open.
