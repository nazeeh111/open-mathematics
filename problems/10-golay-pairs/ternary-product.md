# Binary outputs of a ternary complementary product

A ternary complementary pair consists of finite Laurent polynomials with coefficients in $\{0,\pm1\}$ and constant combined norm $uu^\dagger+vv^\dagger=w$, with $u^\dagger(z)=u(z^{-1})$. Its weight $w$ counts the signs in both rows. For two such pairs consider the ordinary product
$$
 X=ue-v^\dagger f,\qquad Y=ve+u^\dagger f.
$$
The norm of the output is the product of the two weights. This is the classical two-square product over the Laurent ring, equivalent up to row signs and reversals to Craigen's generalized product. His conditions ensure that an integer product is ternary. Here we impose the further condition that each output row is binary throughout an interval of the same length $n$ and zero elsewhere. [R. Craigen, *Products and factorizations of ternary complementary pairs*, Theorems 4–5](https://ajc.maths.uq.edu.au/pdf/34/ajc_v34_p269.pdf) · [R. Craigen, W. Gibson and C. Koukouvinos, *An update on primitive ternary complementary pairs*](https://doi.org/10.1016/j.jcta.2006.09.002)

## Factor supports

**Theorem.** Suppose both input weights exceed one. Then the supports of $u,v$ are translates of each other. The supports of $e,f^\dagger$ are also translates of each other. In particular both input weights are even. More generally the first conclusion holds when the ternary output rows have translated copies of the same finite support. Both conclusions hold for such a support if it is symmetric up to translation.

Write $w_i,w_o$ for the weights. When any product of this form is ternary, the number of occupied output coefficients equals $w_iw_o$ by norm multiplicativity. Before collecting like exponents, its terms number exactly
$$
 (|u|+|v|)(|e|+|f|)=w_iw_o,
$$
where $|u|$ denotes support cardinality. Thus there is exactly one contribution to each occupied output position and none elsewhere. In particular no cancellation or overlap takes place. For binary interval rows $w_iw_o=2n$.

Each nontrivial input pair has two nonzero rows of identical span (maximum exponent minus minimum exponent). Indeed a row of strictly larger positive span would contribute a single nonzero product at that lag, without a cancelling term. A single nonzero row of span zero has weight one. Shift $u,v$ to minimum exponent zero and let their common span be $d$. In general shifts $u\mapsto z^a u$, $v\mapsto z^b v$, $f\mapsto z^{a+b} f$ shift the outputs by $a,b$ respectively. After these changes both outputs start at $\min(\min\operatorname{supp} e,\min\operatorname{supp}f-d)$ because the terms are disjoint. The two output supports, originally translates, now coincide.

Use uppercase $U,V,E,F$ for the unsigned support indicator polynomials of the four rows. Their common output indicator $H$ satisfies the ordinary integer equalities
$$ H=UE+V^\dagger F=VE+U^\dagger F. $$
Subtracting after multiplication by $U^\dagger$ and $V^\dagger$, respectively, gives
$$ (UU^\dagger-VV^\dagger)E=(U^\dagger-V^\dagger)H. $$
If $U\ne V$, the least-exponent coefficient on the right is $\pm1$. The symmetric Laurent polynomial $D=UU^\dagger-VV^\dagger$ has even coefficients at every nonzero lag, by reduction of signed complementarity modulo two. Therefore $D$ cannot be nonconstant, since its least-exponent coefficient would be even. Constancy gives $|U|-|V|=D(1)=|U|^2-|V|^2$, forcing $|U|=|V|$ because their sum exceeds one. Then $D=0$, a contradiction. Thus $U=V$.

Apply this argument also to $(X,Y^\dagger)$ with inner pair $(e,f^\dagger)$ and outer pair $(u,v^\dagger)$. It has exactly the displayed product form. Interval supports of equal length are translates after reversal. The same property holds for any common symmetric support. This proves the theorem.

Each aligned pair on a common support, say $(u,v)$, is equivalent to a weight-two product: $(u+v)/2,(u-v)/2$ is a disjoint complementary pair with half the weight, and the weight-two factor $(1,1)$ recovers the original two rows up to signs and order. Thus a binary interval product cannot have two primitive factors of weights greater than two under this product equivalence. The parity assertion alone implies that at length $n=2p$ for prime $p$ at least one factor has weight two. This is a restriction on a given factorization. Every binary pair itself admits a weight-two factorization by the same half-sum operation.

## Symmetric supports give two smaller binary pairs

Put $a=w_i/2$, $b=w_o/2$, so $n=2ab$. Suppose the aligned inner support $U=V$ is symmetric about the midpoint of its span $d$, so $U^\dagger=z^{-d}U$. Translate to put the output interval at zero. Its indicator factors as
$$ J_n=U R,\qquad R=E+z^{-d}F,\qquad J_n=1+z+\cdots+z^{n-1}. $$
These factors are unsigned indicators: every term in the product is unique, the two parts of $R$ are disjoint, and translating their common origin normalizes both factors to have minimum zero. The original inner pair is conjoint (has the same support in both rows) on $U$. The signed rows $e+z^{-d}f$ and $e-z^{-d}f$ form a conjoint complementary pair on $R$. Compressing the two supports gives binary Golay pairs at **both** lengths $a$ and $2b=n/a$. Reversing and swapping as in the theorem gives the corresponding conclusion for a symmetric outer factor.

Here is the compression argument. If $A\oplus B=[0,N)$ is a direct sum of sets of nonnegative integers including zero, it has a mixed-radix description in which each digit position belongs to exactly one factor. For the elementary induction, take the factor containing 1 to be $A$, and put $k=\min(B\setminus\{0\})$ if $B$ is nontrivial. Then $[0,k)\subseteq A$. Induct on the blocks $[jk,jk+k)$. Earlier elements of $B$ are multiples of $k$, and earlier elements of $A$ fill whole blocks. If earlier sums cover the first position, they cover the block. Otherwise $jk$ is an element of $A$ or of $B$. If it belongs to $B$, adding $[0,k)$ covers the whole block. If it belongs to $A$, no $jk+i$ with $0<i<k$ can be in $B$: the number $jk+k$ would have two representations, $jk+k$ and $(k-i)+(jk+i)$. Thus this whole block belongs to $A$. In this argument the existence of $jk+k$ follows from $jk\in A$, $k\in B$, even at the last block. In all cases a reached block fits in $[0,N)$. Consequently $k\mid N$, $A=[0,k)\oplus k A'$, $B=kB'$, and $A'\oplus B'=[0,N/k)$. Induction gives the description, including the immediate case where one factor is a singleton. [M. Nathanson, *Additive systems and a theorem of de Bruijn*](https://arxiv.org/abs/1301.6208)

For either support, merge consecutive assigned digits into blocks. Map its elements to $[0,|A|)$ by deleting unused digit positions. Equal physical differences have the same within-block digit differences. Indeed, at the largest block where two candidate difference vectors differ, its place value is $P$. The smaller assigned positions have total span at most $P/2-1$, since at least one unassigned radix of size at least two precedes that block after the last smaller assigned position. Thus their two differences cannot bridge a gap of $P$. At the lowest block there is nothing to cancel. The deletion map is an increasing bijection, and each compressed lag collects whole physical lag classes. Their combined correlation sums vanish for a conjoint complementary pair, giving binary complementarity on the compressed interval.

In particular a factor of weight four has two-point support after alignment, hence gives lengths 2 and $n/2$. A factor of weight eight has aligned support of size four. Splitting into the two disjoint half-sum rows gives weight four. Neither half can have fewer than two entries since the other would have larger positive span. Two binomials of the same span have supports which are translates of the same two-point set. Their union is symmetric, giving binary lengths 4 and $n/4$.

## A factor of weight ten

**Theorem.** A binary interval product with a weight-ten factor yields a binary Golay pair at length $n/10$. This holds also for the outer factor by the product exchange above. In particular no length $10p$ with odd prime $p$ admits such a binary interval product with both weights greater than two.

Take the weight-ten factor as the aligned inner pair. The disjoint half-sum rows on its five sites have weights three and two: weights zero or one in a row would leave its partner with a strictly larger positive span. The positive spans coincide. In the three-point row the two gaps must have the same length $s$, since any unequal smaller gap would contribute an uncancelled single term at that lag. The two-point row then has gap $2s$. The start of one progression is displaced from the other by some nonzero distance $r$. By reflecting the entire product if necessary and translating, their union is
$$ T=\{0,s,2s,r,r+2s\}. $$
Disjointness rules out $r=s$ and $r=2s$ as well as $r=0$. The first support equation for the product is a disjoint interval tiling by translates of $T$ at the $e$-sites and the reversal of $T$ at the appropriately translated $f$-sites. The reversed shape has the same four offsets $0,r,2s,r+2s$ and middle offset $r+s$ instead of $s$.

The [all-spacing tiling classification](reflected-five.md) applies solely to these unsigned shapes. After dividing $r,s$ by $k=\gcd(r,s)$, exactly $(r/k,s/k)=(1,3),(2,3),(3,1),(4,1)$ can tile a finite interval. At each ratio the first-return tiling is a unique ten-column block containing one tile of each orientation at fixed offsets. The proof uses a complete 153-cell finite prefix test and exact first-return automata. [Prefix verifier](reflected_tiling.py) · [First-return verifier](reflected_five.py)

The $k$ residue channels in the full interval have sizes differing by at most one. Each nonempty channel tiles independently, hence has length a positive multiple of ten. This implies that all channels are nonempty and have some common length $10m$. In each channel the starts of the $e$-tiles and the $f$-tiles differ by fixed offsets from the starts of the repeated ten-column blocks. Thus, after shifting each outer row by its own constant, its signs occupy precisely the positions $i+10kj$ for $0\le i<k$ and $0\le j<m$. Their complementary norm is preserved by the shifts. The physical difference $(i'-i)+10k(j'-j)$ determines the two displacements uniquely because $|i'-i|<k$. Ordering the positions instead as $i+kj$ gives two binary rows on the interval $[0,km)$. Every nonzero compressed lag sums complete zero correlation classes, proving complementarity at $km=n/10$.

Finally if $n=10p$ with odd prime $p$ and both weights exceed two, then $a,b>1$, $ab=5p$. The unordered half-weights must be $5,p$, including when $p=5$. The theorem would give a binary Golay pair of odd length $p>1$, ruled out by the mirror rule. This leaves the unrestricted existence question at these lengths outside the scope of the product argument.

The determinant and compression arguments are direct. The cited papers establish the product, earlier primitivity theory and additive-system structure. The weight-ten conclusion also uses the exact tiling enumeration linked above. No priority claim is made.

[Integer product controls](ternary_product.py) check explicit binary outputs at lengths 10 and 20 and reproduce the support obstruction for the ten weight-17 representatives in the cited table.

[Lean verification](lean/ternary-product-verification.md) derives both support translations, weight parity, and the twice-prime obstruction from the finite ternary input rows and their actual binary product.

The [weight-13 seed calculation](weight13-product.md) forces descent to length $n/26$ for all seven weight-13 seeds in the published table under the specified operations.
