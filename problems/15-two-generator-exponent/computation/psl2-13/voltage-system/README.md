# A matrix-entry oracle for the bounded characteristic-13 voltage system

The [oracle](oracle.py) computes individual equations, coefficient entries and horizontal words for the [bounded polynomial realization](../bounded-realization.md). It handles the twelve [exported output modules](../output-modules/README.md) and custom generator matrices. It never constructs a grid of 13¹²¹ points or expands a general dense degree-thirteen polynomial. This is an exact way to access the finite systems. The [alternating-column theorem](../../../alternating-column-obstruction.md) proves all normalized systems inconsistent.

### A first query

From this directory, the following queries use the trivial one-dimensional output module.

```sh
python3 -B oracle.py <<'END'
{"type":"horizontal","q":{"v":[[0,1],[12,1]],"s":"u"}}
{"type":"indexed","family":"unit","index":0,"unknown":{"generator":1,"component":0,"powers":[[0,12]]}}
END
```

The first result is the word [1,13,122] for the requested affine element. The second is the matrix entry 12 with right-hand side zero: summing the monomial X₀¹² around a unit-translation orbit gives −1 in F₁₃.

```sh
python3 -B oracle.py --known-module ext_0_10 --catalog
python3 -B oracle.py --known-module simple_2 <<'END'
{"type":"norm","q":{"v":[[0,2],[5,1]],"s":"u"},"relator":{"type":"comm","i":0,"j":3},"conjugator":{"v":[[9,1]],"s":"L"},"X":[[1,4]],"component":0,"unknown":{"generator":1,"component":1,"powers":[[1,2],[4,1]]}}
{"type":"indexed","family":"norm","index":1000,"spec":true}
{"type":"unknown","index":718}
END
```

### Variables and conventions

A matrix coordinate has index 11·column+row, both starting at zero. Matrices X and translation arguments v use sparse [index,value] entries in k=F₁₃. The group generators are positive integers 1–121 for translation by the corresponding matrix unit (subtract one for the coordinate index), 122 for the upper transvection u and 123 for the lower transvection l. Negative letters mean inverses. Words are written as algebraic products, acting **rightmost first**. A horizontal quotient element is (v,s) acting by X↦sX+v. A complement matrix s is given by four row-major entries in SL₂(13) modulo sign, or the strings "1", "u", "l", "U", "L" for identity, the transvections and their respective inverses. The left action on coefficient columns of binary forms uses the inverse substitution. All field arithmetic uses integer residues 0–12.

Each translation generator has an unknown D-valued function f of total degree at most 12. The two complement generators have unknown D-valued functions k of total degree at most 13. Coordinate exponents are at most 12 in both cases. Output coordinates are columns. For a named module the program converts the published right-action matrices by taking inverse transpose; this preserves the indicated submodule/quotient orientation under the right-to-left equivalence. Alternatively `--module FILE` accepts JSON keys `upper` and `lower` containing row-major matrices for left actions on columns. The constructor checks dimension 1 through 12, all 2,184 directed Cayley edges of PSL₂(13) and the vanishing transvection norm. The default module is trivial.

The chosen lift of (v,s) is the ordered product of the 121 unit lifts to their coordinate powers, followed by the positive Cayley-tree word for s. For testing a model supplying a prescribed lift above I as an independent input, `--identity-lift` adds generator 124 with degree bound 12 and uses it whenever v=I. It also adds the relator comparing 124 with the ordered lift of I to the kernel norm tests. Its own thirteenth power is the target, so the singular-unit laws apply only to generators 1–121. Either presentation describes the same existence decision: any separating realization admits such a chosen good lift, and any solution still satisfies every bad-lift law.

### Constraint types

For a point X and an output coordinate, an equation returns a list of sites [generator, point, output-weight-vector]. The sum of dot products of these weights with the unknown generator polynomials at those points is the left-hand side. Coincident sites are combined modulo thirteen. Passing an `unknown` with generator, component and sparse exponent vector returns the actual coefficient entry instead. Equivalently pass `unknown_index` to select a column from the global numbering. The result includes the right-hand side.

* `origin` sets the chosen complement generator's voltage at zero to zero. `presentation` enforces the supplied complement relator by its zero-based index 0–6. `split` instead returns the equality for any Cayley edge [s,g]; the seven verified relators already suffice to enforce all these edge equalities.
* `unit` sets the thirteenth power of the ith unit lift to the identity. `bad` imposes the thirteenth power of the chosen word over q. Direct bad requests reject invertible pure translations and check q¹³=1. Including q=1 is harmless.
* `norm` enforces the cyclic norm of a horizontal kernel relator, optionally conjugated by a supplied affine element c. For a vertical relator function r, its returned expression is the sum over 0≤j<13 of D(sʲs_c)r(c⁻¹q⁻ʲX). The complement and translation voltages in the conjugating lifts cancel, so this formula needs no materialized conjugating word. The code independently checks that r's word projects to the identity. Relator types are `power`, `comm`, `presentation`, `conjugate` (a complement generator conjugating a matrix unit), and optionally `extra`. The `edge` relator is also supported.
* `target` sets the named output coordinate of the chosen I-lift's thirteenth power at X=0 equal to one. Solve **one branch per coordinate**, each with all homogeneous constraints. These target rows are alternatives, not simultaneous constraints. Scalar rescaling accounts for an arbitrary nonzero value.
* `word` returns the displacement row for any supplied horizontal loop. `horizontal` returns a chosen lift word or relator word, its projected translation and its projected complement matrix.

The quotient presentation consists of the elementary abelian unit generators, the seven verified [complement relations](../output-modules/presentation.json), and the action relations. Collecting translations to one side bounds its order by |V||S|, and it maps onto V⋊S, proving equality. Thus the listed relator voltages normally generate the entire vertical kernel. It is sufficient to test their norms for all bad q: N_q(c·r)=c·N_(c⁻¹qc)(r). The set of bad elements is conjugacy invariant, and all arguments X are tested. This is what permits the complete indexed catalogue to omit an extra conjugator index. Commutators and action discrepancies are required to have zero bad norms; their own voltages may be nonzero in a nonsplit extension.

### Complete random access

The [catalogue](catalog.py) names the six row families `origin`, `split`, `unit`, `bad`, `norm` and `target`. The default presentation has 7,630 normal relator seeds; some of their norms are redundant. Use `--catalog` to obtain valid family sizes and total columns for a module. Indices are zero-based Python integers. An indexed query takes a family and row index and optionally a column index. With `spec:true` it returns the underlying request. Pure invertible entries in the uniformly indexed bad-element slots are identified as skipped and correspond to zero equations. To decode a column use `{"type":"unknown","index":0}`; monomial powers are returned as sparse [variable,exponent] pairs. The [scalar catalogue](scalar-catalog.json) records one full set of dimensions.

For point tests it is enough to range over integer tuples β with 0≤βᵢ≤12 and Σβᵢ≤13, embedded in k. Every word displacement is linear in the unknown coefficients, evaluated after affine-linear substitutions, with total degree at most thirteen even after reduction by Xᵢ¹³=Xᵢ. In the basis ∏ binom(Xᵢ,αᵢ) on this same lower set, evaluations at β are triangular in a linear extension of coordinatewise order, with diagonal entries one. These **395,398,746,722,184,679** points therefore determine each reduced displacement polynomial. They are indexed combinatorially, without storing them. Direct rows accept either `X` or `point_index`. The same lower-set enumeration at degree twelve or thirteen numbers the monomials within each generator block.

The complete systems remain large. The oracle computes only the requested word, sites and coefficients; it supplies neither a feasible dense matrix nor a rank verdict.

### Verification

```sh
python3 -B verify.py | diff -u verified.txt -
```

The [checks](verify.py) validate all twelve named modules and compare the row oracle with direct numerical composition on a three-dimensional output. These comparisons include conjugated kernel norms with nonzero values, bad powers, a complement relation and the target. In the optional identity-lift presentation the scalar [polynomial model](../polynomial-model/README.md) produces bad displacement 8, also obtained by direct determinant evaluation along the actual orbit. Zero voltages satisfy the checked homogeneous rows and fail the inhomogeneous target. A one-coordinate cyclic example verifies an explicit monomial coefficient. These checks establish the tested oracle behavior, without solving any target branch.

The [column-weight calculation](column_weights.py) replays the primitive and coefficient counts preceding the obstruction. Run `python3 -B column_weights.py --test` and compare with [the recorded output](column-weights.txt).
