# The twelve possible small output modules

Over F13, the nonzero indecomposable PSL2(13)-modules killed by the cyclic norm of an order-thirteen transvection are exactly:

* L_a=Sym^a(F13²), for a=0,2,4,6,8,10, of dimensions 1,3,5,7,9,11;
* six nonsplit modules E_(a,b), where (a,b)=(0,10),(2,8),(4,6),(6,4),(8,2),(10,0), each of dimension twelve, with submodule L_b and quotient L_a.

This classifies possible output modules, not elementary-kernel extensions realizing a good power. It supplies no counterexample.

## Exact computations and replay

```sh
gap -r -q --nointeract presentation.g | diff -u presentation.txt -
python3 compute.py | diff -u output.txt -
python3 verify.py | diff -u verify.txt -
```

GAP 4.15.1 verifies that the seven relators define a group of order 1092 and that the prescribed upper/lower transvections give an isomorphism onto PSL2(13). The presentation was obtained with `IsomorphismFpGroupByGenerators` on the projective-line action of those transvections. The checked presentation is explicitly stored in `presentation.json`; replay does not depend on regenerating that algorithm's presentation.

`compute.py` uses only Python's standard library. It computes H¹ from exact relation equations and checks that principal cocycles satisfy them. For each simple L_a it gets H¹ dimension one only at a=10. It directly computes H¹(S,Hom(L_a,L_b)) for all twelve unordered pairs with a+b≤10, obtaining

```
dim Ext¹(L_a,L_b) = 1 if a+b=10, and 0 otherwise.
```

The reversed zero cases agree by duality; all six nonzero orientations are computed directly. Clebsch–Gordan in total degree below thirteen gives the same dimensions from the simple-module H¹ results. `modules.json` exports both generator matrices of every module, and the explicit generator cocycle of each extension. All matrices use row actions; `ext_a_b` has submodule L_b and quotient L_a.

`verify.py` uses the exported matrices, with no H¹ computation. It independently follows all 2184 positive Cayley edges through the 1092 projective matrices, checks every defining relation, checks the norm sum is zero, and checks all nilpotent ranks. Each simple restricts to one J_(a+1); every extension restricts to one J_12. The latter also proves the extension is nonsplit and indecomposable. Norms for nontrivial powers of h are the same operator; conjugation therefore covers all order-thirteen elements, including both unipotent classes.

## Why the list is complete

Let T=C13 and N=N_S(T)=T⋊C6. The torus splits over F13 and rescales log(h), so every N-module decomposes into homogeneous Jordan strings. Norm zero restricts their lengths to at most twelve. Since [S:N]=14 is invertible, any indecomposable S-module M is a summand of the induction of one such string J_r. Mackey decomposition on the projective line gives

```
Res_T Ind_N^S J_r = J_r ⊕ (F13[T])^r.
```

Norm zero excludes every free block. Thus Res_T M=J_r and dim M=r≤12. In particular its S-submodules form a chain, since a single Jordan block has a unique invariant subspace of each dimension. This argument works over F13 itself.

For completeness of the simple list, any simple S-module has a nonzero T-fixed vector and hence an N-eigenvector: the torus C6 splits over F13. It is therefore a quotient of a principal-series module of dimension fourteen. Realize these as homogeneous functions on the fourteen projective points, with even degree m=0,2,4,6,8,10 modulo twelve. Degree-m polynomials form L_m. The sum-of-products pairing with homogeneous functions of degree 12-m has L_m orthogonal to L_(12-m), because the sum of every degree-twelve homogeneous polynomial over projective points is zero. Dimension counting identifies the quotient with L_(12-m)*. These polynomial modules are simple and self-dual for degrees at most twelve. Consequently the simple modules are L_0,L_2,...,L_12; L_12 has dimension thirteen and is excluded by norm zero.

Every adjacent pair of simple factors of the uniserial M is a nonsplit extension. Since dim M≤12, its labels satisfy a+b≤10. The exact Ext calculation forces a+b=10, already using dimension twelve. Hence M has at most two factors. Each of the six one-dimensional Ext spaces has a unique nonsplit isomorphism type, because nonzero scalars are absorbed by automorphisms of a simple end factor. This proves the twelve-type classification.

In an actual extension, choose a Q-submodule of the kernel maximal among those missing a fixed nonzero good power. The V-fixed kernel subspace in that quotient is indecomposable as an S-module: every nonzero S-submodule there is Q-stable and contains that power. It must therefore be one of these twelve types. This does not bound the whole extension kernel by twelve.
