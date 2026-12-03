# Exact four-party purities for a normalized eight-party tensor

Use the amplitude formula, logical character order and Eisenstein integer convention of the [previous tensor](trit-candidate.md), substituting the [new coefficients](trit_sphere_coefficients.txt) and squared coefficient norm 9000680. Orthogonality of the nine ternary characters gives unit norm. Every four-party marginal has full rank 1296. Its purity lies between 318666608057/273416311560600 and 67215762701/57561328749600, inclusive. The maximum is below 1/856. The minimum exceeds the required 1/1296.

From the problem folder run `python3 -B trit_sphere_certificate.py` with NumPy. It computes all 35 complementary cut pairs by physical Gram matrices over the Eisenstein integers and independently computes the same purities by summing squared logical Weyl correlations. Modular full-rank tests certify the Schmidt ranks. Purity and the Schmidt spectrum agree on complementary cuts for a pure tensor.

The search varied the complex coefficient matrix at fixed Frobenius norm. This permits departures from an isometry when searching for approximate states. Run `python3 trit_sphere.py --steps 600 --temperature 180 --export /tmp/ame-sphere.txt` to repeat the floating-point search. The checked-in integer table fixes the tensor independently of the optimizer.
