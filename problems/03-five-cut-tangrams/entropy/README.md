# Elementary source words with repetition separation 10

There is an infinite word over 17 letters in which any two occurrences of the same nonempty factor of length $t$ start at distance at least $10t$. This also supplies a source over 20 letters for the five-letter codebook.

Let $G_n$ be the set of length-$n$ words with this separation property, and set $a_n=|G_n|$. There are $q a_{n-1}$ extensions of words in $G_{n-1}$ by one letter over an alphabet of size $q$. Any failed extension has equal length-$t$ factors at distance $d<10t$, with the later factor a suffix. A violation with $t=1$ forces the new letter to agree with one of at most nine preceding letters, so at most $9a_{n-1}$ extensions fail this way.

For $t\ge 2$, the two copies of their length-$(t-1)$ prefix already lie in the proper prefix of the extension. Therefore $10(t-1)\le d<10t$. For fixed $t$ and $d$ in this range, deleting the last $t$ letters gives a word in $G_{n-t}$ and determines the deleted suffix. Indeed, $d\ge10(t-1)\ge t$, so the earlier copy lies wholly in the retained prefix, at a position determined by $t$ and $d$. Each $t$ thus accounts for at most $10a_{n-t}$ failed extensions. Counting an extension more than once can only increase the bound.

It follows that

$$a_n\ge(q-9)a_{n-1}-10\sum_{i=0}^{n-2}a_i.$$

Take $q=17$, with $a_0=1$. Inductively, if $a_j\ge4a_{j-1}$ for $1\le j\le n-1$, then $3\sum_{i=0}^{n-2}a_i\le a_{n-1}$. This follows by summing $3 a_i\le a_{i+1}-a_i$. Inserting it in the recurrence gives $3a_n\ge14a_{n-1}\ge12a_{n-1}$, so $a_n\ge4a_{n-1}$ for every $n\ge1$. The empty sum covers $n=1$. The prefix tree has finite branching and nonempty levels of every depth. By König's infinity lemma, an infinite branch gives the required word.
