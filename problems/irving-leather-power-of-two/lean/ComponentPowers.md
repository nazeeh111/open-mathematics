# Component products in Lean

`ComponentPowers.lean` defines the Irving–Leather sequence by the stated natural-number recurrence. It uses the component cap vector 1, 2, 3, 10, 16, 48, 131, 394, 1485, 4063, 11155 for positive sizes one through eleven. The formal conclusions quantify over every list of positive component sizes and bound the product of the corresponding cap entries.

* `sixteen` bounds every such product by 195024 when the sizes sum to 16 and each is at most eleven. `sixteenStrict` compares this bound to a₄ directly.
* `nineAllPowers` proves a strict bound by aₖ whenever k ≥ 4, the sizes sum to 2ᵏ and each is at most nine.

The kernel checks every necessary multiplicative inequality in two finite tables. Induction on the component list then bounds all partitions through size 16 or 64 as required. For larger powers, it checks each of the nine inequalities bⱼ¹²⁸ < a₇ʲ, derives aₖ² ≤ aₖ₊₁ from the recurrence and propagates the strict comparisons by squaring. A second induction multiplies the resulting bounds over the full component list.

The separate [component argument](../component-powers.md) supplies the implication from stable matchings to component products, the seven-person enumeration, the eight-person cap and the finite-degree bounds. The Lean file verifies the arithmetic consequences of the displayed vector. Run `lake env lean ComponentPowers.lean` in the pinned Lean 4.19.0 package.

The axiom audits for `sixteen`, `sixteenStrict` and `squareStep` reported `propext` and `Quot.sound`. The all-powers theorem also uses `Classical.choice`.
