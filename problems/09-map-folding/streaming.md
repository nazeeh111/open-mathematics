# Three-row recognition requires linear memory in a constant number of passes

A randomized algorithm that reads the prescribed crease labels in $p$ left-to-right passes and recognizes unrestricted flat foldability with worst-case error at most $1/3$ requires $\Omega(n/p)$ bits of state for a $3\times n$ grid (counting finite control). This holds even on a family with a uniform horizontal seam. A deterministic one-pass algorithm can store the labels and decide the problem using $O(n)$ total working bits by [enumerating succinct certificates](succinct.md). Processing time after the pass is unrestricted in this space statement. The later [three-row preprint](grid-hardness.pdf) proves NP-completeness for unrestricted recognition with only the crease labels supplied.

## An exact comparison in Morgan's ray diagram

Take a two-row map with the first horizontal crease a valley. Describe each internal vertex by the compass direction of its unique minority crease. This Justin word determines all labels. Consider a word

$$
\operatorname{rev}(A)\ E\ B\ W\ N^t,
\qquad A,B\in\{N,S\}^*,\quad t>|A|+|B|.
$$

Here $\operatorname{rev}$ reverses symbol order. Use Morgan's equivalence between static two-row folds and valid ray diagrams. There are three horizontal runs. The initial run travels right to E, turns down and travels left along the middle run to W, then turns up and travels right along the final run. A north or south marker emits a downward ray. At a lower run that it encounters, it needs a marker of the same type. Between consecutive markers or endpoints on a run, if the whole intervening segment has lower paper, the visible lower markers in its interior must have equal numbers of Ns and Ss. Morgan treats endpoints as segment boundaries. [Morgan, §§1.1.1 and 2.2–2.2.1](https://erikdemaine.org/theses/tmorgan.pdf)

Let $e>w$ be the horizontal coordinates of the E and W turns. The last run extends past $e$. Otherwise its $t$ markers at distinct coordinates would each have to hit a matching marker on the initial or middle run, which together have only $|A|+|B|$ markers. A marker cannot terminate on an unmatched endpoint or turn. Because the last run passes the E join, it must be higher than the initial run: any height between the middle and initial runs crosses the E join, and equality gives contact. The initial run must in turn start strictly to the right of $w$, since the vertical join at W connects the middle and last runs. Thus the whole initial run lies over the middle run, with the last run above both.

Read the two lower runs from E toward W. Their marker strings in this direction are $A$ and $B$. Every marker of $A$ must match a distinct, identically labeled marker of $B$ in order. Give N weight $+1$ and S weight $-1$. Between successive matches, the skipped letters of $B$ have total weight zero. This also holds between E and the first match. Indeed, each such interval on the initial run is constrained, and its visible lower markers are exactly the skipped middle markers in its interior. In particular the signed walk along $B$ is at the **same height before every matched step** as the walk along $A$.

Conversely, suppose $A$ can be matched in $B$ from E with these zero-weight skips before the first match and between matches. Place the matched markers at identical coordinates. End the initial run just past its last match, still strictly inside $(w,e)$ and before any remaining marker of $B$. The final short piece of this run sees no interior markers. If $A$ is empty, choose a short initial run with no marker of $B$ underneath. Place the entire last run above the other two, with every one of its markers strictly past $e$. Its first segment overhangs and its later segments have no paper beneath them. This centerline is simple, all rays that meet another run match, and the constrained segments satisfy balance. It therefore describes a valid flat state. No condition is needed on the unused suffix of $B$.

## Encoding equality and set disjointness

For two length-$m$ strings $u,v$ on N and S, the word $u E v W N^{2m+1}$ folds exactly when $u=\operatorname{rev}(v)$. Matching two equal-length strings uses every marker. Conversely, the exact match has empty skips.

For an $m$-bit set indicator $x$, build $A(x)$ by concatenating $m$ blocks. Block $i$, numbered from zero, starts with a walk of four N steps from height $4i$ to $4i+4$. Immediately after the first step if $x_i=0$, or the second step if $x_i=1$, insert the two-letter excursion SN. Build $B(y)$ with the same four rising steps per block and insert **two** SN excursions: one immediately after the first step, and one after the second step if $y_i=0$ or the third step if $y_i=1$. Thus $|A|=6m$ and $|B|=8m$.

If $x_i=y_i=1$, $A$ has an S step down from height $4i+2$. At that height $B$ has no S step. Excursions in other blocks start at distinct heights. Equal matched heights make a fold impossible. If the sets are disjoint, align the four rising steps in each block and match the single excursion of $A$ with the excursion of $B$ at its prescribed height. Every skipped excursion is a complete SN of weight zero. The preceding construction gives a fold. Consequently

$$
\operatorname{rev}(A(x))\ E\ B(y)\ W\ N^{14m+1+r}
\quad\text{folds exactly when}\quad x\cap y=\varnothing
$$

for any $r\ge0$, interpreting the bit strings as sets. This map has $28m+4+r$ columns.

## Passing to three rows and to the actual labels

Use the [boundary padding lemma](hardness.md#adding-an-outer-row-preserves-the-answer). The new row's along-row hinge labels complement the old bottom row's. All hinges joining the two rows are mountains. Deleting the new row from a witness and the converse adjacent-layer construction prove equivalence for the static model.

The column stream begins with the two between-row labels of the first column. Each later record gives the three hinges connecting to the new column, then its two between-row labels. To generate the next record, retain the preceding two-row seam label. It is the majority label at the next vertex except at W, where it is the minority. Give the new east, north and south segments the majority label except in the indicated minority direction. Append the padded labels as above. In the prefix, every letter is N or S, so the seam retains its initial valley throughout. Thus the prefix records through $\operatorname{rev}(A(x))$ depend only on $x$, and the remaining records depend only on $y$. Their lengths are fixed at each $m,r$.

## Space lower bounds

Split the column stream at that boundary. Two parties can simulate $p$ full sequential passes by sending the complete machine configuration at every boundary and rewind between parties. There are $2p-1$ transfers. They know the input length and may share the algorithm's random coins. A machine with $s$ bits of state therefore gives a protocol of cost at most $(2p-1)s$ for disjointness with the same worst-case error. Razborov's distributional lower bound implies bounded-error randomized communication cost $\Omega(m)$ (constant error can be amplified by a constant number of repetitions). Choose $m=\lfloor(n-4)/28\rfloor$ and use the remaining columns as $r$ additional tail markers. This proves the bound at every sufficiently large $n$. [Razborov, *On the distributional complexity of disjointness*](https://people.cs.uchicago.edu/~razborov/files/dis.pdf)

The same asymptotic bound applies to the repository's row-major serialization. One row-major pass can be simulated with three column passes, one for each row. Within a pass, delay each column’s between-row label until the next record supplies its eastward hinge, emit the east label and then the delayed label, and flush the last column at end of stream. Omit missing boundary hinges. This uses only constant additional state. The resulting bound is $(s+O(1))p=\Omega(n)$.

For exact deterministic one-pass recognition, equality alone gives an elementary proof. The $2^m$ possible prefixes $u$ need distinct configurations: appending $E\operatorname{rev}(u)WN^{2m+1}$ distinguishes $u$ from every other prefix of the same length. Hence no fixed finite automaton recognizes foldability in column order. Nor is foldability definable by a fixed monadic second-order sentence over the original labeled strip-incidence structure. Cells and hinges can be represented by constantly many copies of each column position. Incidence is described by equality or succession of columns and the copy types. Quantification over a set then becomes quantification over one set of column positions per copy type. Such a sentence would give an MSO sentence on finite words and hence a finite automaton. This argument is specific to the original grid structure, without an auxiliary binary layer-order relation. [Thomas, *Languages, Automata, and Logic*, Theorem 3.1](https://www.labri.fr/perso/anca/Logic/thomas96_handbook.pdf)

## Reproduction and proof scope

[equality_stream.py](equality_stream.py) emits three-row labels in repository order. For independent finite checks it builds a SAT instance with pairwise order variables, both directed-triangle exclusions on every triple, and all prescribed hinge and same-side noncrossing constraints. The SAT oracle never uses the ray criterion. With CaDiCaL on the indicated path:

~~~sh
python3 equality_stream.py NS SN
python3 equality_stream.py --check /path/to/cadical --max-length 3
python3 equality_stream.py --disjointness --check /path/to/cadical --max-length 1
~~~

At equality lengths 0 through 3 the check found respectively 1/1, 2/4, 4/16 and 8/64 foldable instances, matching the diagonal in every case. At one disjointness bit it found three yes-instances and one no-instance on 32 columns. The all-length proofs use Morgan's diagram theorem and the explicit constructions above.

Lean 4 verifies the generic deterministic equality cut and multipass simulation, including the bound $m\le(2p-1)s$ for a $p$-pass machine recognizing an encoded equality instance. The ray argument, the reduction on grid labels, the randomized communication lower bound and the general space upper bound have separate written proofs. [Lean streaming theorem](lean/StreamEquality.lean)
