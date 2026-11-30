# Bounded Hall–Witt closure

For square-one elements $u,v,w$, the Hall–Witt identity in the convention $[u,v]=u^{-1}v^{-1}uv$ specializes to
$$
[[u,v],w]^v\; [[v,w],u]^w\; [[w,u],v]^u=1.
$$
If two of the three unconjugated triple commutators vanish, then so does the third. Every tree built from the marked involutions by brackets evaluates to a square-one element of $G_4$. This follows inductively from $[s,t]=(st)^2$ and the admissibility law. Thus the special form of Hall–Witt applies even when $u,v,w$ are large commutator trees.

The [verifier](hall_witt.py) starts with the survivors of [the existing tree reductions](tree_reduction.py), and with every prefix of each surviving word. For each root of the form $[[u,v],w]$, it records both cyclic rotations. It also uses equivalent tree decompositions furnished by the existing rank-three rules. The search expands at most the selected number of root rotations from the initial nodes. It then propagates known vanishing through the recorded Hall–Witt triples and through parent brackets whose child is known to vanish. A surviving word remains an unresolved test. Each vanishing certificate uses identities valid in $G_4$.

Run `python3 hall_witt.py` from this directory. Its default rotation depth is one. The fingerprint concerns the remaining digit words in lexicographic order with one newline after each word.

| Rotation depth | Nodes | Cyclic triples | Zero seeds | Remaining words |
| --- | ---: | ---: | ---: | ---: |
| 1 | 57,013 | 30,977 | 480 | 15,910 |
| 2 | 98,380 | 65,992 | 726 | 15,910 |
| 3 | 131,918 | 93,938 | 791 | 15,910 |

All three runs start with 15,922 surviving words. In the depth-one run, the same seeds and parent brackets alone eliminate zero further words. The Hall–Witt implications account for all 12 additional eliminations. The remaining list has SHA-256 fingerprint `838d07bb302a91e10add36b5414dbf78d43cebade53fb02b5b8da73b12dfba32`.
