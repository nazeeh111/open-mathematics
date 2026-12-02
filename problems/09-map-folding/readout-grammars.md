# Grammar size for readouts of a folded grid

The [multiple-pass construction](mirror-register.md#multiple-passes) gives a fixed, fully labeled grid with exponentially many possible sequences of comparison readouts. Even a grammar designed specifically for that one grid can require exponential size to generate exactly its readouts. The bounds below apply to output descriptions. A decision algorithm for the original MV input has only to answer whether a fold exists.

Let $k\ge2$ be even and put $D=\{000,001,010,011,100,101,110\}$. A pass contains $k$ frames. Read frames in physical column order, emitting one symbol of $D$ per frame with the three port names and polarities transported from the base frame. A horizontally reflected pass reverses the order of the frames. The copying theorem both forces agreement in every fold and realizes every $x\in D^k$ simultaneously on all passes. Thus on $p$ passes, width $p(13k+4)$, the language is exactly the words consisting of $p$ alternating copies of $x$ and its reversal, beginning with $x$. The alphabet positions are observed comparisons; a symbol is a three-bit word.

## Three passes and context-free grammars

For $p=3$ the language is $\{x\,\mathrm{rev}(x)\,x:x\in D^k\}$. Any binary context-free grammar generating exactly this finite language needs at least
$$
\frac{7^{\lceil(k+1)/2\rceil}}{(3k+1)^2}
$$
nonterminals. Here internal nodes concatenate at most two child yields and terminal leaves emit at most one symbol. Any ordinary context-free grammar can be put in this form with a number of nonterminals linear in its written size, by splitting long productions and introducing symbols for terminal leaves. Unary and empty rules are harmless.

For each of the $7^k$ words choose one finite parse. Starting at its root, descend into a longest child while the yield length exceeds $2k$. At the first node of length at most $2k$ its length is at least $k+1$, since its parent had integer length greater than $2k$. Group the chosen parses by this node's nonterminal and its interval of positions. There are at most $(3k+1)^2$ possible intervals.

Within a group, substituting one selected subtree into another preserves grammaticality, length, and positions outside the interval. Each coordinate of $x$ occurs at positions $j$ and $j+2k$ for $0\le j<k$. An interval of at most $2k$ positions cannot contain both. Hence the outside positions already determine $x$ and its entire output word. A substitution cannot change the interval's content. The common interval fixes at least $\lceil(k+1)/2\rceil$ distinct coordinates, because within it each coordinate appears at most twice. The group contains at most $7^{k-\lceil(k+1)/2\rceil}$ different words. Counting groups proves the bound, regardless of grammar ambiguity.

## Derivations using a bounded number of intervals

Consider a linear context-free rewriting system. A nonterminal produces a tuple of at most $f$ strings (its fan-out). A production combines at most $r$ child tuples, using every child string exactly once in the parent's tuple, with fixed terminal strings also permitted. The start symbol produces one string. Fix $f,r\ge1$. These assumptions include binary interval concatenation and allow discontinuous constituents. [Formal definition of linear, non-erasing composition](https://aclanthology.org/P11-1046.pdf#page=3)

Take $p=4f+1$ passes and write $N=pk$ for output length in symbols. If the grammar has $a$ nonterminals and $b$ productions, then
$$
a+b \;\ge\; \frac{7^{k/(4r)}}{(N+1)^{2(r+1)f}} .
$$
In particular the bound is exponential in grid width for fixed $f,r$. The grammar may depend on the entire pattern and on $k$.

Choose one derivation for each word and define a node's length as the sum of its component lengths. Linearity and non-erasure place each component at a definite interval of the output, with disjoint interiors. Choose a deepest node of length greater than $N/2$. Every child has length at most $N/2$.

* If some child has length at least $N/(4r)$, designate one such child. Group by its nonterminal and the ordered list of its component intervals. Their union misses an occurrence of each coordinate of $x$. Indeed the forward passes give $2f+1$ occurrences of that coordinate spaced $2k$ apart. An interval of length $h$ contains at most $1+h/(2k)$ of them. All designated intervals together cover at most $f+N/(4k)=2f+1/4$ forward occurrences, fewer than $2f+1$. As before the outside fixes the entire word. Interchanging child derivations within a group preserves the outside and all component lengths, so the child contents are fixed. Their positions cover at least $k/(4r)$ distinct coordinates since no coordinate occurs more than $p$ times in the output.
* Otherwise the children together contribute less than $N/4$ positions (zero for a leaf). The chosen production contributes more than $N/4$ literal terminal symbols. Group by this production and the ordered intervals of all components of the parent and each child. These data fix the positions and values of the production's literal symbols: within each parent component the rule specifies its interleaving of literal strings and entire child components. At least $k/4$ coordinates of $x$ are fixed in this group.

There are at most $a(N+1)^{2f}+b(N+1)^{2(r+1)f}$ groups. The grammar fixes the arity and tuple lengths for each group key. Empty string components can use length-zero intervals. Each group has at most $7^{k-k/(4r)}$ words. Comparing with $7^k$ gives the claimed inequality.

These results exclude a polynomial-size exact compilation of the indicated readout language using either of these grammar models with fixed bounds. They leave open whether existence of a valid stack can be decided in polynomial time, and do not assert the same grammar bound for encodings from which the readouts require further computation.

The [readout checker](readout_words.py) reconstructs the physical frame sequence from the actual cell ranks and designated comparisons. Run `python3 readout_words.py` in this folder. It checks all 49 two-frame inputs at three and five passes and a four-frame example. The [Lean proof](lean/ReadoutGrammar.lean) verifies the binary-tree length and contiguous-factor lemmas and uniqueness of a three-pass word after equal-length substitution with fixed exterior. The grammar counting bounds and the bounded-fan-out extension are proved above.
