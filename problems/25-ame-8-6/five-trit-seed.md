# A rank-nine ternary sector attaining rank 27 on five sites

There is a four-uniform **mixed** eight-qutrit state of rank nine with two five-site marginals of rank 27. The explicit state is a normalized stabilizer projector. Coupling this sector to eight qubits to make an AME(8,6) still requires an isometry satisfying additional equations.

Take the six rows below in symplectic coordinates, with X exponents followed by Z exponents. Each digit is in the field of three elements.
```text
11111000 | 00000000
00000000 | 11112000
21101121 | 00102102
22121220 | 22200011
01110101 | 10200022
11002121 | 11100220
```

With $ZX=\omega XZ$, choose the displacement representative $D(x,z)=\omega^{x\cdot z/2}X^xZ^z$, where division by two is in the ternary field. The six rows span an isotropic rank-six subgroup S. The average of its 729 representatives is a projection P. Pauli trace orthogonality gives $\operatorname{Tr}P=9$. The nonidentity weights 5, 6, 7 and 8 have multiplicities 30, 134, 282 and 282, respectively, so every four-site marginal of $P/9$ is flat. On a five-set B its reduced state is a normalized projector of rank $3^5/|S_B|$, where $S_B$ is the subgroup supported in B. The [exact check](five_trit_seed.py) gives the following counts. Number sites from zero, and encode a set by the sum of the corresponding powers of two.

| Five-site rank | Number of sets |
|---:|---:|
| 27 | 2 (masks 31 and 182) |
| 81 | 7 |
| 243 | 47 |

## Conditions on an eight-qubit coupling

For each of the 81 Pauli labels of the two logical trits, the verifier enumerates the 729 physical representatives in its normalizer coset. Twenty-eight nonidentity labels have minimum physical weight three and 52 have minimum weight four. Thus an AME supported on this code must have logical marginal exactly $I_9/9$, and its binary coupling is an isometry V from nine into 256 dimensions. Four-site requirements within this ansatz can be tested without the full physical tensor. For each four-set B, let $G_B$ be the logical labels having a representative supported in B. For every $L\in G_B$ and every bit Pauli Q supported in B the expectation of $L\otimes Q$ in the normalized logical–bit purification must vanish, except at the joint identity. The physical Weyls outside the normalizer already have zero compression. These conditions suffice by Pauli expansion.

Each $G_B$ contains nine labels. Six of the 70 groups are abelian, comprising three distinct groups that occur twice each. The remaining 64 contain noncommuting logical Pauli operators. The union over four-sets containing any particular single site is all 81 labels on seven sites. Hence these seven output qubit erasures are individually correctable. At the last site (index seven) the only missing directions are the two nonidentity multiples of the logical line represented by $00000001\mid01011102$. That site's output can depend only on one ternary logical measurement. The 28 analogous unions for pairs of bit sites each miss between four and 24 labels. Thus the equations alone, at the level of this support count, allow information to reach some bit pairs as required by the [eight-qubit code bound](trit_relax.md).

## Numerical test and replay

A local ternary Clifford transformation gives the graph basis and the two parity checks in the verifier. Applying a Fourier transformation on site zero, then removing diagonal quadratic terms with coefficients $(0,1,2,2,0,0,0,0)$ in the graph matrix, sends all six listed rows to graph-stabilizer rows $(x,Gx)$ satisfying $Hx=0$. This gives the nine orthonormal graph characters used by the [isometry optimizer](trit_opt.md).

Starting at seed 27, 70 mean-objective steps gave a largest numerical normalized cut excess of 0.610983. All 70 cut excesses remained positive, with minimum 0.470973. The dense direct check for the first cut gave 0.484651. Every isometric coupling here has the specified exact ternary *sector* in the mathematical parametrization. A floating-point isometry and its positive residuals do not constitute an eight-party AME witness or a proof that this sector cannot work.

Run `python3 -B five_trit_seed.py` for the finite checks. With NumPy, run the search from the problem directory:
```sh
python3 -B - --steps 70 --seed 27 <<'PY'
import five_trit_seed as seed
import trit_six as model
model.GRAPH, model.CHECKS = seed.GRAPH, seed.CHECKS
import trit_opt
trit_opt.main()
PY
```
