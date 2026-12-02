# Finite coefficient tests for two unpaired inner taps

At the prime five, normalize the four coefficients and the two initial row signs as in the [sparse-filter reduction](sparse-filters.md). Put the degree equal to one in the spacing diagram, with coordinates $x=r/d$, $y=t/d$ and $0<x<y<1/2$. The inner coefficients are $c$ at $r$ and either $2h$ at $t$ or $-2\lambda h$ at $d-t$, where $c=\pm2$, $h\in\{-2,-1,1,2\}$, and $\lambda\in\{2,3\}$. The constant and leading coefficients are one and $\lambda$.

For a fixed spacing, a query at $ir+jt+kd$ imposes the coefficient equation of $AW^*=\lambda BW$. Each positive site supplies two binary signs, each negative site supplies two zeros, and the origin supplies two ones. Concatenation of copies preserves the modular equation, so any positive finite word extends far enough to supply all signs in a finite set of queries. Satisfiability of a finite prefix leaves existence of a finite word undecided.

The [SAT implementation](tap_prefix_sat.py) translates a coefficient equation into a weighted sum of signed variables modulo five. It divides the sum in two and gives each side an indicator for its required residue. The signs select a unique residue on each side, and the clauses permit at most one common selected residue. A second encoding expands the complete local truth table. Every returned model is checked against the modular equations. The [LRAT verifier](tap_prefix_lrat.py) independently checks the unit propagations used to derive an empty clause and identifies the original coefficient rows needed for the contradiction.

In a fixed relatively open cell, two offsets share sign variables when their triples agree in value at every closure vertex. Extra coincidences at an individual point give additional constraints on a true word. Thus an unsatisfiable cell instance excludes every point it contains. For a smaller set of coefficient rows, the replay records their affine sign conditions and the equalities needed to reuse a positive variable. The contradiction holds wherever those recorded conditions hold. Moreover a sign character on triples transports the proof if it equals one at each occurrence of the normalized origin and is constant on the positive occurrences of each shared variable. Multiplication of both rows at an occurrence by that character scales each equation by one common sign. In particular, in full dimension the 32 coefficient choices form four orbits.

The [chamber generator](tap_chambers.py) samples all points, edges and two-dimensional regions cut out by a finite list of lines in the open triangle. The [union verifier](tap_guard_coverage.py) computes areas by a separate rational vertical sweep. It checks critical lines and individual interval endpoints for omitted lower-dimensional pieces. The [combined replay](tap_guard_verify.py) reconstructs each recorded subset of coefficient rows, checks the orbit and required geometries, and verifies its contradiction before computing coverage.

## Reproduction

Run from this folder with Python 3.10 or later and CaDiCaL 2.1.2. The scripts locate the CaDiCaL bundled with the pinned Lean distribution through `nstack-extra lean --print-prefix`. The `--solver /path/to/cadical` option accepts a separate installation.

~~~sh
python3 tap_chambers.py
python3 tap_guard_coverage.py
python3 tap_prefix_sat.py --test-orbits
python3 tap_prefix_sat.py 3 --orbits
python3 tap_prefix_sat.py 4 --orbits
python3 tap_prefix_lrat.py 4 --case 0 -2 -1 2
~~~

The default test triangle is spanned by homogeneous triples ((700011,1900017,6100000)), ((700012,1900017,6100000)), and ((700011,1900018,6100000)). At radius three, 24 of the 32 coefficient choices give unsatisfiable prefixes. The other eight admit prefix models. At each of radii four, five and six, all 32 are unsatisfiable for this triangle. At radius four, separate flat-encoding checks exclude each representative on only the coefficient rows cited by its split-encoding proof. A verified regional exclusion concerns the specified filter shapes and spacing region. The unrestricted binary Golay length question remains open.

## Certified subregions

The archived set contains 479 contradictions. Replaying the coefficient equations, then taking the exact union of their spacing regions, gives the following percentages of the area of the open triangle. The percentages measure spacing ratios. Each family has uncovered points in this initial archive. The supplementary certificates below extend its coverage.

| Side of the second tap | Absolute second lift parameter | Excluded area |
| --- | ---: | ---: |
| Right | 2 | 98.632% |
| Right | 1 | 96.071% |
| Left | 2 | 99.752% |
| Left | 1 | 92.922% |

The [receipt](certificates/unpaired-guard-coverage.json) gives exact rational areas and an uncovered point for each family. To reproduce it, run the following commands from this directory.

~~~sh
mkdir -p .fold-run/sparse
gzip -dc certificates/unpaired-guards.jsonl.gz > .fold-run/sparse/replay-guards.jsonl
python3 tap_guard_verify.py .fold-run/sparse/replay-guards.jsonl > .fold-run/sparse/replay-coverage.json
cmp .fold-run/sparse/replay-coverage.json certificates/unpaired-guard-coverage.json
~~~

## Exclusion for both placements when the second lift has magnitude two

For either placement of the second tap, neither field root admits a positive binary word when $|h|=2$. On the left the additional 77 guard records are combined with the prefix obstruction $d-2t<r$ proved for every feasible word in [the left-tap argument](unpaired-left.md). Thus the half-plane $d-2t>r$ and its boundary $d-2t=r$ can be removed before the geometric union. On the right 218 additional records suffice on their own together with the original archive. After restriction to the relevant sign orbits, 117 contradictions on the left and 300 on the right are replayed. Every one of the sixteen resulting regions covers the entire open spacing triangle, including all rational lines and individual interior points. The [left receipt](certificates/unpaired-left-two.json) and [right receipt](certificates/unpaired-right-two.json) list the cases separately.

~~~sh
python3 unpaired_branch_audit.py left 2 certificates/unpaired-guards.jsonl.gz certificates/unpaired-left-two.jsonl.gz
python3 unpaired_branch_audit.py right 2 certificates/unpaired-guards.jsonl.gz certificates/unpaired-right-two.jsonl.gz
~~~

Independently, fix coprime positive integers $a<b$ and set $r=as$, $t=bs$. For $(a,b)$ equal to $(1,2),(1,3),(2,3),(1,4),(1,5)$, both placements and all coefficients are excluded at every positive scale. The [projected proof archive](certificates/unpaired-fixed-ratios.json.gz) supplies coefficient contradictions whose affine guards restrict to intervals and points in $0<s/d<1/(2b)$. The verifier checks each contradiction and covers every interval between critical values, as well as each interior critical value itself. For example, the following command checks the full ray $t=3r$.

~~~sh
python3 tap_fixed_ratio.py 1 3 certificates/unpaired-fixed-ratios.json.gz
~~~

## Classification of all asymmetric spacings

With $|h|=1$, the right placement has no positive modular word. The left placement has precisely one possible spacing, $(r,t,d)=(3s,4s,9s)$, where $s$ is a positive integer. Two normalized triples $(c,h,\lambda)$ survive there, $(-2,-1,3)$ and $(2,-1,2)$. The [left receipt](certificates/unpaired-left-one.json) checks 943 records and the [right receipt](certificates/unpaired-right-one.json) checks 729. The geometric test includes the independently proved large-gap restrictions in [the left-tap proof](unpaired-left.md); on the left it also inserts the two equations $3r=d$, $9t=4d$ solely for the indicated coefficient cases. Every other point must satisfy a certified exclusion. Together with the magnitude-two receipts above this covers all 32 normalized cases.

For the first exceptional case put $x=z^s$. In ascending exponent order the factor and cofactor of $W(x)$ over the field of five have coefficients $(1,2,0,4,2)$ and $(1,3,4,1,2,4)$. In the second case the corresponding coefficient lists are $(1,3,0,1,2)$ and $(1,2,4,4,2,1)$. The first cofactor is antireciprocal and the second reciprocal. Substituting $x=z^s$, cancelling the cofactor in the ordinary polynomial equation, and adjusting the root sign in the antireciprocal case leaves the dilated quartic in both cases. The [quartic block argument](reflected-five-equal.md) gives an actual binary Golay pair of length $n/10$ for a binary Golay input of length $n$. The degree-nine filters have binary length-ten words at $s=1$; repeating each individual sign column $s$ times gives a modular word for the dilation.

~~~sh
python3 unpaired_branch_audit.py left 1 certificates/unpaired-guards.jsonl.gz certificates/unpaired-left-one.jsonl.gz
python3 unpaired_branch_audit.py right 1 certificates/unpaired-guards.jsonl.gz certificates/unpaired-right-one.jsonl.gz
~~~

The [arbitrary-degree sparse-filter theorem](sparse-filters.md) forces the prime to be five whenever there are four occupied terms. The [reflected interior](reflected-five-equal.md), [midpoint](midpoint-strips.md), and asymmetric cases now give the same $n/10$ descent. Consequently both modular factor orientations of a *smallest* outside-family Golay pair have at least five nonzero terms at every odd prime dividing its length.
