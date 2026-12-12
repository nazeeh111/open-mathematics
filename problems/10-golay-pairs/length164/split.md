# A search for selectors divisible by a fourth power and the opposite factor

Consider the exact binary aperiodic question in [the research plan](../../../RESEARCH_PLAN.md#m10). Use [the two signed reductions](../paper.tex) and [the common divisor lemma](descent.tex). At length 164 the two reciprocal irreducibles of degree 20 are $f=\mathtt{17ce7d}$ and $g=\mathtt{1b4e5b}$, in low-bit-first polynomial notation. Both choices of order are used below. The orders of $S,T$ at each irreducible of $J=J_{164}$ sum to its order in $J$. The lemma proves this for ordinary, uncapped multiplicities. This fact concerns actual signed pairs. Unsigned solutions to the selector equation can have extra factors.

Normalize $S_0=T_0=1$ by negating one row and alternating both rows as needed. These operations complement the respective masks in combinations generating both independent flips. Reversing the second row exchanges the masks. The computations target every mask with
$$P=\gcd(S,J)=(1+z)^u f^4g,\quad Q=J/P=(1+z)^{3-u}g^3,\qquad u=1,2.$$
We allow all partner valuations consistent with $J\mid ST$. Write $S=Ph$, $T=Qk$. The second relation holds since $h$ and $Q$ are coprime. Put $d=\deg P=100+u$ and $e=\deg Q=163-d$. The mirror and normalized endpoint conditions say
$$h+h^*=Q,\quad k+k^*=P,\quad h_0=k_0=1$$
in widths $e+1,d+1$ respectively. We must have
$$hk=S\cap T.$$
Its defect is a palindrome of width 164. Indeed $h^*k^*+hk=J+T+S$ and $(S\cap T)^*+(S\cap T)=J+S+T$. Thus 82 low coefficients suffice.

## Traversal

The [scanner](split.cpp) encodes the lower free coefficients of $h$ at positions 1 through $\lfloor e/2\rfloor$ by the reflected Gray code of the index, setting their partners by reflection. If $e=62$ then $h(1)=1$ fixes the middle bit, and if $e=61$ it holds automatically because $Q$ has a simple zero at one (differentiate the mirror relation at one). Remove $g\mid h$ by polynomial remainder. This removes exactly $2^{20}$ of the $2^{30}$ eligible inputs for each order. Dividing by $g$ gives the same mirror problem with degree $e-20$ and the same condition at one. Each orientation and scalar order therefore contains 1,072,693,248 distinct first masks.

For fixed $h$, the defect map on $k$ is linear. Each reflected free pair contributes the column
$$h v+S\cap(Qv),\qquad v=z^j+z^{d-j},$$
using just one monomial at a coincident middle site. The affine base has constant one, lower free bits zero and reflected bits set by $P$. A necessary test asks whether the base image lies in the span of the columns modulo $z^{64}$. After a pass the scanner solves again in 82 coordinates, tracking the preimages of pivots and retaining each dependency as a kernel direction. It emits the entire affine fiber. All products here are carryless, and only coefficients below degree 82 are needed, so the native 128-bit truncated products suffice.

The [auditor](split_audit.py) restores the full masks, checks the index, gcd, mirror conditions and ordinary polynomial identity, and computes a digest of the sorted triples. A regular partner descends to length 82 by the block argument in [Section 2](../paper.tex). For the others it uses [the sign test](../quadratic-signs.md) and independently records parity contradictions. Bit $k$ of a contradiction selects lag $k$. At each lag draw all ordinary edges within the same one of $S\setminus T$ and $S\cap T$. Exactly half must have unequal endpoint signs. Across the selected lags every vertex has even degree but the sum of the required half counts is odd.

The native coverage, the passage from the common divisor lemma to descent, and the Python sign tests are outside Lean. The [kernel theorem](../lean/CommonFactor.lean) starts with the original binary and nonwrapping correlation predicates. Its divisibility relation writes each integer row as an integral polynomial multiple plus twice a finite error. This is equivalent to binary divisibility by lifting the quotient and halving the even difference.

## Result and scope

**No binary aperiodic Golay pair of length 164 has a selector with multiplicities $(4,1)$ in either order.** This also rules out $(3,0)$ because the partner would have $(1,4)$. The [preprint](descent.pdf) proves descent for all odd $m$ at length $4m$ when both selectors have equal or complementary halves. At 164 the [one-sided half-period exclusions](half_reflection.md) and the exact multiplicity sums now leave only $(4,0)$ paired with $(0,4)$ and $(3,1)$ paired with $(1,3)$, allowing either factor order. Neither the full length nor the general conjecture is settled.

| Fourth-power factor | Order at one | Pass low 64 | All ordered pairs | Regular partner | Sign parity |
| --- | ---: | ---: | ---: | ---: | ---: |
| 17ce7d | 1 | 4,188,766 | 1,075 | 1,024 | 51 |
| 17ce7d | 2 | 7,746,701 | 1,059 | 1,023 | 36 |
| 1b4e5b | 1 | 3,800,597 | 1,065 | 1,024 | 41 |
| 1b4e5b | 2 | 15,398,526 | 1,129 | 1,023 | 106 |

The four runs cover 4,290,772,992 normalized first masks. The [receipt](split.json) includes every nonregular pair with its lag subset. In each record the fields are the Gray index, the masks $S,T$, the verdict and the lag mask. The [independent verifier](split_verify.py) uses no scanner imports. It obtains all 4,094 regular pairs from $S=(1+z^r)(S\cap T)$, solving separately at $r=1,2,41,82$. It enforces the exact scalar order with the residue $S\bmod(1+z)P=P$ and removes the extra-$g$ subspace. It reconstructs every partner of each of the 221 distinct first masks represented by the 234 nonregular records, using ordinary lag equations on 82 color bits. The combined triples reproduce the four sorted SHA-256 digests. This is an output audit. To test the absence of unreported first masks rerun the enumeration.

### Full replay

Run from the problem directory using Python 3.10 or later with assertions enabled and a C++17 compiler supporting unsigned 128-bit integers. The scanner prints the index and quotients $h,k$ in each output row. Only the index is decimal. Each log gives the two factors, the half-open range and the count passing the first test. Output order may depend on scheduling.

~~~sh
mkdir -p .run
python3 length164/split_verify.py
c++ -std=c++17 -O3 -pthread length164/split.cpp -o .run/split
python3 length164/split_audit.py .run/full --binary .run/split --threads 8 > .run/full.json
cmp .run/full.json length164/split.json
python3 length164/split_interval.py .run/sample --binary .run/split --threads 3 > .run/sample.json
cmp .run/sample.json length164/intervals.json
~~~

### Formal replay

Lean 4.19.0 checks the general signed norm obstruction and all 234 individual sign exclusions. The generator reuses the existing packed lag checker. Its theorem for membership in each generated list concludes `MajoritySigns.Excluded 164 s t`, which quantifies over original binary rows with the two indicated masks. The axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. The generation of the literal lists, the comparison with the receipt, the regular descents, the factor arguments and the native coverage are external.

~~~sh
python3 length164/split_lean.py
cd lean
for m in Golay Mirror SelectorIdentity FromGolay CommonFactor CommonFactorCheck SignParity QuadraticSigns MajoritySigns HalfReflection164Packed Split164_01 Split164_02 Split164_11 Split164_12
do
  LEAN_PATH=. lean -j1 -s 65536 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1
done
~~~

### Remaining search

Choose the selector of order two at one as first. Before interval tests the [signature constraint](balanced-signature.md) leaves 549,218,942,976 masks per fourth-power orientation. In each mixed orientation exact divisibility leaves $2^{40}(1-2^{-10})^2=1,097,365,192,704$ masks by inclusion-exclusion on $f,g$ in the quotient. Thus a sufficient cover has **3,293,168,271,360** first masks before further filtering.

The [interval scanner](split_interval.py) checks the first $2^{26}$ of $2^{40}$ raw Gray indices in each orientation by default. Both fourth-power intervals yield only regular partners, 8,184 each. The mixed intervals yield none. [Replay counts and digests](intervals.json). For the mixed pattern the native scanner can include inputs divisible by an extra $f$ because it filters only $g$ in the quotient. The auditor checks the full gcd and separates any such $(4,1)$ record. The fourth-power scan omits the optional signature filter. Each interval is a superset of the required inputs at its indices. Continue with disjoint half-open ranges using `--begin` and `--end` and a distinct output folder per range. Almost all indices remain. The obstacle is eliminating the coupled partner systems for the two balanced patterns at scale.

### Sources and status on 11 December 2026

The [public problem tracker](https://isitsolved.com/open/IIS-O-0302) still lists the exact length question as open. A search of arXiv, Hexagon, public mathematical discussions, GitHub issues and repositories found no resolution or prior proof of the stated descent. This is a search finding, with no priority claim. [Đoković and Kotsireas, Section 3.4](https://arxiv.org/pdf/1310.5773#page=5) give periodic pairs at 164. [Half-compressions and joint realization](https://arxiv.org/abs/2612.04384) concerns periodic pairs and the classical lengths. Neither supplies the required 163 separate cancellations. [Borwein and Ferguson](https://www.norbertwiener.umd.edu/crowds/documents/borwein_ferguson.pdf) supply the length-82 exclusion. The project baseline is [the earlier proof and computations](https://github.com/nazeeh111/open-mathematics/tree/86f857693443136d73b3de43e2ebb99d62816063/problems/10-golay-pairs).

Nazeeh Abdul-Hadi selected and directed the investigation and specified verification and publication criteria. OpenAI Codex developed the arguments, implemented and ran the checks, and drafted the preprint. An independent fresh-context Codex review checked the descent and traversal and recovered the regular counts by a separate linear calculation. It did not perform a second exhaustive traversal.
