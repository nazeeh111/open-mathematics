# A ternary reciprocal trinomial word forces the prime five

Let $p$ be an odd prime with $\lambda^2=-1$ in $\mathbb F_p$. Suppose $P$ is a trinomial with nonzero constant and leading coefficients, and $U,Y$ are two finitely supported polynomials over $\{0,1,-1\}$, at least one nonzero. If
$$P^*U+\lambda P Y=0$$
in $\mathbb F_p[z]$, then **$p=5$**. The field-five example in [the original trinomial checker](six_tap_clusters.py) attains this prime. In particular, six-term filters of the form $P+\lambda z^D P^*$ considered in [the cluster reduction](six-tap-17-clusters.md) admit no positive binary Golay input at any odd prime other than five. The restriction to aligned filters is essential to this argument.

The [integer-coordinate and midpoint arguments](six-tap-17-clusters.md) exclude all split primes at least 17. They also exclude the centered trinomial at 13. Here is a separate finite obstruction for arbitrary unequal gaps at 13. Scale $P=1+cz^r+\sigma\lambda z^s$ with $0<r<s$ and $\sigma=\pm1$; the initial equation forces the form of its leading coefficient. If necessary reverse $P$ and interchange the rows, negating one, to make $r<s-r$. The first delayed term then forces $c\in\{1,-1,2,-2\}$. Choose either root $\lambda=5,8$ at 13.

Extend both words by zeros to integer indices. For every $t$ define
$$
e_t=U_t-\sigma Y_t+cU_{t+r},\qquad
f_t=-\lambda(\sigma U_{t+r}+Y_{t+r}+cY_t).
$$
The original equation in degree $t+s$ says exactly $e_t=f_{t+s-r}$. In particular every triple of $e$ values at offsets $0,r,2r$ is also a triple of $f$ values at the same offsets, and conversely, as $t$ varies over all integers.

Use the nine ternary column pairs as letters. Each of the $9^4=6,561$ four-letter windows is a directed edge from its first three letters to its last three. Store the three $e$ labels and three $f$ labels computed on successive adjacent letters. Begin with all edges. Retain an edge only when (i) its two vertices are reachable from the zero vertex and can reach zero using the current edge set and (ii) each of its two label triples occurs as *both* types of label triple in the current edge set. Repeat until the edge set stops changing.

Every edge of an actual word survives each round. In a fixed residue modulo $r$, the windows form a path starting and ending at the zero vertex because the words have finite support. The shifted equality of labels supplies all required matches, possibly on a different residue path. Both properties hold initially and continue to hold as long as all actual windows remain. This induction requires no independence of the shifts $r$ and $s$. A nonzero word would contain an edge with a nonzero letter.

For both signs of $\sigma$ and both roots, $|c|=1$ gives edge counts $6561,129,1$, and $|c|=2$ gives $6561,313,81,1$. The sole final edge is the all-zero loop in every case. The [checker](ternary_strip.py) reconstructs every edge and tests the loop itself. A separate base-nine implementation gave the same elimination counts. The field-five control with $(\lambda,c,\sigma)=(2,1,1)$ retains nonzero edges.

~~~sh
python3 ternary_strip.py > .fold-run/ternary-strip-13.json
cmp certificates/ternary-strip-13.json .fold-run/ternary-strip-13.json
~~~

Lean 4.19 checks the sixteen certificates and proves that both finite ternary rows vanish from the displayed field-thirteen recurrence. The theorem uses only standard Lean axioms. The polynomial reduction and the six-term search below are external. [Theorem and axiom report](lean/StripThirteenChecked.lean)

From the problem folder, with Lean 4.19 on PATH, replay in a clean output directory:

~~~sh
cd lean
build=$(mktemp -d)
export LEAN_PATH="$build"
mkdir -p "$build/Strip13"
for m in StripPruning StripThirteen StripIntervals Strip13/Case{0..15} StripThirteenChecked; do
  lean -DwarningAsError=true -o "$build/$m.olean" "$m.lean" || exit 1
done
~~~

## Two translated three-point arithmetic progressions

Suppose a modular filter of a binary Golay input has support
$$\{0,a,2a,D,D+a,D+2a\}$$
with six distinct exponents. Then **the prime is five**, independently of $a,D>0$ and without assuming that the two triples have proportional coefficients. This bound is attained by a length-ten binary Golay pair.

The [six-term theorem](six-tap-primes.md) leaves only 5, 13, and 17. Write $W=P(z^a)+z^D Q(z^a)$, with $P,Q$ quadratic trinomials. Use the raw, phase-sensitive candidates for three reflected pairs at each of 13 and 17. The six positions sort in three possible ways as $D/a$ ranges over $(0,1),(1,2),(2,\infty)$. At the two omitted endpoints positions coincide. Reassigning each ordered coefficient list to $P,Q$ accordingly and taking the union covers all geometries. The other field root is obtained by interchanging the binary words and replacing $W$ by its normalized reciprocal; the support is invariant under this reflection. Independent enumeration of all four interior field coefficients with the activation and short-lift tests reproduced the same candidate lists.

With substitution $z\mapsto z^a$ understood on the short factors, the modular equation gives
$$E=AQ^*-\lambda BP=z^D F,\qquad F=\lambda BQ-AP^*.$$
Along the progression of step $a$, use the alphabet consisting of the zero pair and the four binary sign pairs. Every actual word in one residue class has a single interval of occupied positions. For a label length $k$, enumerate the length-$k+2$ windows with no zero strictly between two occupied sites. These are edges from the first $k+1$ letters to the last $k+1$. Store the two $k$-tuples of coefficients of $E,F$. The same zero-to-zero reachability and label-intersection pruning applies: translation by $D$ matches each $E$ window with an $F$ window, potentially in another residue class. All windows for a genuine word survive every pruning round. Reading both lists in decreasing physical order yields the same conclusion.

| Prime | Candidate pairs $(P,Q)$ | Surviving $k=1$ | Surviving $k=2$ | Surviving $k=3$ |
| ---: | ---: | ---: | ---: | ---: |
| 13 | 2,412 | 2,380 | 904 | 4 |
| 17 | 1,836 | 1,808 | 40 | 4 |

Each final row has $Q=\epsilon P$ for a sign $\epsilon$. The factor $1+\epsilon z^D$ has reversal $\epsilon(1+\epsilon z^D)$. Cancelling it in the ordinary polynomial identity gives a three-term filter for the original binary pair, with root changed by at most a sign. The [binary trinomial obstruction](sparse-filters.md) excludes this possibility. The field-five filter $1+z+3z^2+z^3+2z^4+2z^5$ admits a length-ten pair. The [checker](two_triple_filters.py) tests its modular convolution and all nine ordinary positive lags. The [receipt](certificates/two-triple-filters.json) gives both elimination counts and each surviving coefficient list before cancellation.

~~~sh
python3 two_triple_filters.py > .fold-run/two-triple-filters.json
cmp certificates/two-triple-filters.json .fold-run/two-triple-filters.json
~~~
