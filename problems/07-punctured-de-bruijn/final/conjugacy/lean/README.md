# Lean check for constant window derivatives

`maskOfCoordinateDerivatives` proves the homogeneous mask conclusion on every binary cube from a constant derivative along each unit-coordinate vector and vanishing at zero. It derives two-face parity and reuses the corresponding theorem from the [moments proof](../../../moments/lean/).

`maskOfWindowDerivative` proves the sliding-window reduction on the same cube. It takes a surjective additive shift, a direction whose first $n$ iterates cover the coordinate basis, and a constant difference at each of the $n$ window coordinates. It uses surjectivity of each iterate to transport each constant derivative to the corresponding coordinate direction, then applies the mask theorem. For multiplication by a primitive element $\alpha$ and a nonzero direction $u$ in the field, the proof in the [conjugacy argument](../README.md) uses $u,\alpha u,\ldots,\alpha^{n-1}u$ as the coordinate basis. The finite-field basis calculation, window bijectivity, and identification of the recurrence remain in that argument.

Run from this directory with Lean 4.19.0.

    build_dir=$(mktemp -d)
    lean --root=../../../moments/lean -o "$build_dir/CubeFaces.olean" ../../../moments/lean/CubeFaces.lean
    LEAN_PATH="$build_dir" lean -o "$build_dir/ConstantDerivative.olean" ConstantDerivative.lean
    LEAN_PATH="$build_dir" lean Acceptance.lean

The acceptance file checks both universal statements, verifies that the first-coordinate derivative of AND is nonconstant, and prints the axioms used by each theorem.
