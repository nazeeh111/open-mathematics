# Why the two binary candidates have reflected factor languages

Let `f = (01,23,4,21,0)`, let `b` be its fixed point beginning in 0,
and let θ reverse a finite word and interchange 3 and 4. Write π for
the letter interchange alone. Set `g = f³`. Direct substitution gives

| x | g(x) | θ(g(π(x))) |
|---|---|---|
| 0 | 0123421 | 1234210 |
| 1 | 0423 | 4230 |
| 2 | 01 | 10 |
| 3 | 0421 | 4210 |
| 4 | 0123 | 1230 |

Each row satisfies `g(x)0 = 0θ(g(π(x)))`. Moving the final 0 to the
front one block at a time gives `g(u)0 = 0θ(g(θ(u)))` for every
finite word u. In particular, when θ(u)=u, the word g(u)0 equals its
own θ-reflection.

Start with the prefix 0 of b and successively replace each prefix P
by g(P)0. The result remains a prefix because b=g(b) and every g-image
begins in 0. Its length strictly increases and each such prefix equals
its θ-reflection. Reflecting any occurrence inside a sufficiently long
one proves that the factor language of b is closed under θ.

The [second coding](../candidates/README.md) maps x to the reversal of
the first coding's image of π(x). Thus its binary factor language is the
reversal of the first one's. This holds for arbitrary factors, including
ones starting and ending inside codewords, by taking a finite covering
source block and reflecting it. Reversing the two fragments interchanges
them, so reversing all four variable images carries any occurrence to
an occurrence in the other language. Either candidate avoids the target
if and only if the other one does.
