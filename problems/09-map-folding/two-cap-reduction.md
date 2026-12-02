# Constructive winding test for two-cap orientations

In a fully labeled three-row map, take the column profile $0\,1^L\,0$ with $L\ge1$. In a column with profile $1$, the transverse arrows order the faces $A<B<C$. Profile $0$ orders them $C<B<A$. The middle-row arrows $m_0,\ldots,m_L$ equal $1$ when they point toward increasing column. The [profile encoder](orientation_profiles.py) uses Maekawa parity to determine the two outer-row arrows from these data. At an internal boundary of the run, both outer arrows are opposite to the middle arrow.

Define the signed winding of the interior arrow word by

$$
W=\sum_{i=0}^{L-2}(-1)^i(2m_{i+1}-1).
$$

The following conditions each suffice for a flat fold and give an explicit layer order.

- If $L$ is odd, $W=0$.
- If $L$ is even, $|W|=1$ and $(m_0,m_L,W)$ lies outside $\{(0,0,+1),(1,1,-1)\}$.

## Inserting an equal pair

An equal adjacent pair in the interior word has total contribution zero to $W$. Deleting it leaves the remaining signs unchanged because the suffix shifts by two. Continue to an alternating word, possibly empty. In an alternating word all surviving summands have the same sign, so its length is $|W|$.

Each deletion shortens the $1$ run by two. To undo a deletion at interior arrows $m_j,m_{j+1}$, replace the three faces of column $j$ of the shortened map by triples of consecutive layers. Each triple consists of copies of the same old face, now assigned to the three physical columns $j,j+1,j+2$. List the copies in increasing or decreasing column order according to the restored arrow in that row. The two restored middle arrows agree. The corresponding outer arrows point oppositely. Both old transverse directions are copied to each of the three new columns.

All surviving longitudinal arrows retain their directions and pages under this replacement. In either longitudinal page, the endpoints of distinct old hinges were distinct faces, so replacing each old face by its interval of copies preserves the relative order of endpoints of the old hinges. Every new longitudinal hinge spans consecutive ranks within one triple. On a transverse page, all three copies of the old hinge nest because the two endpoint triples are ordered in opposite physical directions. Their positions relative to endpoints of every other old transverse hinge are unchanged. Hence the expanded order obeys every directed hinge and all four noncrossing page constraints. This argument also applies to inserting two equal middle arrows within any constant-profile run.

If the alternating word is empty, the base profile is $010$. All four cap assignments fold by the [universal-profile construction](orientation_profiles.py). If one bit remains, the base profile is $0110$. Its only infeasible middle words are $010$ and $101$. The [verifier](two_cap_reduction.py) stores the six other orders and rejects these two words by four-endpoint closure. For the one-bit word the sign of $W$ is $2m_1-1$, so those two failures give precisely the stated exceptions in the base case. Expanding the successful bases in reverse deletion order proves sufficiency for all lengths. The implementation keeps a stack of surviving arrows and a forest of column groups. Cancelling creates one node with three children. Traversing the forest in the required order separately for each row emits each cell once, giving $O(n)$ time and space for the witness. Necessity at larger widths remains open.

## A failure of reverse erasure

Equal-pair erasure can lose foldability in the broader class with shared transverse profiles. Use profile $010010$ and middle arrows $11101$. Tripling its fourth column and inserting two zero arrows gives profile $01000010$ and middle arrows $1110001$. The two fully specified label strings in row-major hinge order are

```text
width 6   011111000001000101111101100
width 8   0111111001000001000101100111110111000
```

Both pass Maekawa parity. The width-eight map has an explicit order checked against the arrows and same-page pairs. The width-six map has a contradiction under the sound four-endpoint closure, so no layer order exists. The profiles here have four changes. Thus this is a counterexample to bidirectional erasure for general constant-profile runs.

## Reproduction

Run from the problem folder.

```sh
python3 two_cap_reduction.py --check
```

The check validates 690 constructed two-cap folds through $L=9$, the two width-four contradictions and both sides of the erasure counterexample. Passing a middle-row word directly prints the constructed order when the sufficient condition applies.
