# Weight-14 commutator test for finiteness

Write $G=G_4$ and let $a_0,a_1,a_2,a_3$ denote its marked involutions. For a digit word $i_1\cdots i_n$, use the left-normed commutator $[a_{i_1},\ldots,a_{i_n}]$, with a one-letter word interpreted as the generator. The test here uses only words of length 14.

For any group with a generating set, the simple left-normed commutators of weight $n$ in that set normally generate $\gamma_n$. For the induction step, kill the simple commutators of weight $n$. Each simple commutator of weight $n-1$ is then central because it commutes with every generator. By the induction hypothesis these elements normally generate $\gamma_{n-1}$ in the quotient, so the entire subgroup is central and $\gamma_n=1$ there. The reverse inclusion follows from the definition of the lower central series. By the [finite residual calculation](upper.md), $\gamma_{14}(G)=1$ is equivalent to finiteness. Thus independently proving the remaining words trivial would prove finiteness, and proving any one of them nontrivial would prove infinitude.

## Exact reductions

For square-one $u,x$, the commutator $[u,x]=(ux)^2$ is square-one and central in $\langle u,x\rangle$, by admissibility. Hence every prefix value is square-one. An adjacent repeated letter yields $[u,x,x]=1$, or $[x,x]=1$ when it is the first pair. Also $[x,u]=[u,x]^{-1}=[u,x]$, so the first two digits can be interchanged. Permuting all four generators is an automorphism by universality. The enumeration chooses the smallest tuple for each of these symmetries, with digits assigned in order of first occurrence.

The [admissible rank-three model](lower.md) in the algebra modulo the relations selected by `lower_bound.py --pairs` has order $2^{11}$. By the order of $G_3$ stated in [Kourovka Notebook 20.50](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/11/21tkt.pdf#page=164), the marked surjection from $G_3$ to this rank-three model is an isomorphism. An identity verified in these three model generators is therefore valid under substitution of arbitrary square-one elements of $G$. This argument also covers duplicate or identity substitutions, using the universal property on marked square-one elements.

The verifier uses the model in three ways.

1. It discards any word with an initial commutator that is trivial in the rank-three model, testing lengths two through six when the prefix uses at most three letters. Every weight-six simple commutator in the rank-three model is trivial by its degree-five truncation. In particular a whole word supported on at most three letters can be discarded.
2. It verifies $[u,x,y,x,y]=1$ in the exact model. Here $u$ may stand for any nonempty prefix value, since it is square-one. A block $xyxy$ starting anywhere after a nonempty prefix therefore kills the whole word.
3. It groups weight-four prefixes with exactly three letters by both their letter set and their value in the exact model. Replacing a prefix by an equal one leaves the whole word value unchanged. The verifier compares the canonically relabeled words after that replacement, retaining only the least word. If a lesser replacement already meets a vanishing rule, the original vanishes with it.

The reductions leave an exact test of **17,048** words. They discard only words known to vanish or words equivalent, up to an automorphism, to a strictly smaller canonical representative. The strict decrease guarantees that the reductions eventually reach a surviving representative or a word known to vanish.

The same list has a direct description. Start with either `01203` or `0123`, and extend to length 14 with digits from `0123`. Omit equal adjacent digits and any alternating four-digit block. After `01203`, if either `1` or `2` occurs in the extension, the first such digit must be `1`. After `0123`, if either `0` or `1` occurs in the extension, the first such digit must be `0`. This follows from the model's prefix tests, which force the fourth distinct digit to occur by position five. For a prefix with four distinct digits, first-pair symmetry acts by interchanging `0` and `1` in the extension. For the `01203` prefix, the equal weight-four tests reduce the extension under the interchange of `1` and `2`, using $[u,x,y,u]=[u,y,x,u]$. Enumerating from these two starting strings independently reproduces the count and fingerprint.

## Reproduction

Run `python3 residual_words.py` from this directory. The verifier prints counts by reduction and a SHA-256 fingerprint of the surviving digit words in lexicographic order, with one newline per word. The successive counts are 265,721 after labeling and omission of adjacent repeats, 177,148 after first-pair symmetry, 174,076 with full support, 49,208 after the rank-three prefix test, 21,616 after the internal block test, and 17,048 after identifying equal weight-four prefixes. The final fingerprint is `11872d74db02295a00d077720e1eed37b609e733463084f303001671bbb82615`. The count is a reduction of the finiteness question. The surviving word values in $G$ remain undetermined.

## Further reductions in the universal group

Of the 17,048 words above, **1,126 vanish in the universal group** by additional three-involution identities. The remaining **15,922** still give a necessary and sufficient test for finiteness. Their values remain unknown.

For a direct example, take arbitrary involutions $a,b,c,d$ and put $B=[b,a]$, $C=[c,a]$, $D=[d,a]$. In the exact rank-three group the identity
$$
[[[u,a],v],a]=[[u,a],[v,a]]
$$
holds. It transfers to any three square-one elements by universality. Successive applications and symmetry of the first commutator give
$$
[a,b,c,a,d,a,b,a,c,a]=[B,C,D,B,C]=1.
$$
The last group has at most three square-one generators and class at most four. This kills every extension of the prefix 0120301020 regardless of the length of the extension.

The [tree calculation](tree_reduction.py) stores a bracket as an unordered pair since the commutator of two square-one elements equals its inverse. It applies the displayed rank-three identity in both directions. For a node with several such expressions, the calculation records its possible decompositions into brackets of at most three distinct subexpressions. All subexpressions are square-one. A decomposition on one, two or three such inputs vanishes when its number of leaves exceeds one, two or four, respectively. This follows from the nilpotency class bound, since bracketing elements of weights $i,j$ yields weight at least $i+j$.

Two other checks use centralizers. A bracket commutes with both its inputs, and any element commuting with both inputs commutes with their bracket. Also, if $[s,v]=1$, then $[[s,t],v]=1$ if and only if $[[v,t],s]=1$. To verify the forward implication, the [rank-three checker](tree_models.py) starts in the order-2048 model and closes the identity under conjugation by the marking and left multiplication by the two hypothesized relators. It reaches the conclusion word. Every element reached belongs to the normal closure of the hypotheses, so the implication holds for every square-one substitution. Interchanging $s$ and $v$ gives the converse. The same checker tests the displayed unconditional identity and all 243 weight-five marking commutators for the class bound.

Run `python3 tree_reduction.py`. The input digest agrees with the 17,048-word list above. The first pass proves 712 word values zero. Testing centrality of the remaining prefixes and final brackets brings the total to 1,126. The SHA-256 of the 15,922 remaining digit words, sorted with one newline after each, is `10daa565fdd7efdf40c947dfe0895c9ad345bac793d54d47e78275bcd09c9910`. The reduction makes no assertion of independence among the remaining tests.
