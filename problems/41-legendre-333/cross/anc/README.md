# Verification of cross-correlation uniqueness

Use Python 3.10 or newer with assertions enabled and a C++17 compiler supporting 128-bit integers. From this directory run

```sh
python3 -B check.py
c++ -std=c++17 -O3 independent.cpp -o independent
./independent
```

The Python proof calculation uses the parity condition in the article.
It visits 97,298 and 82,656 vectors for the two signs. The evaluations
modulo 1,999 leave 34 and 12 after the first test, then 2 and 0.
The C++ calculation works over the integers and does not filter by
parity. It multiplies basis elements to obtain the quadratic forms
and counts 2,605,514 and 2,565,408 candidates. Requiring a zero
coefficient of the first power of the ninth root leaves 270 and
172. The full coefficient calculation leaves the same two vectors.

The Python calculation also uses the recurrence for
$z^j+z^{-j}$ at a primitive 37th root. For the norm of
$172+81(z+z^{-1})$ in the real subfield it gives
7,141,579,425,471,922,744,646,286,316,915,092,451. The prime
427,423 divides this integer exactly once. Since this prime is
minus one modulo 37, any word factoring the element as a product
with its conjugate would have to vanish modulo a quadratic factor.
The determinant of multiplication by that word would be divisible
by the square of the prime. This is a separate check of the
quadratic obstruction in the article. The C++ calculation finds the
quadratic lift by trying all 427,423 possibilities until a valid
one occurs.

The two examples of size 31 and the complete small enumerations
are independent of the proof. Neither program tests existence at
333. The implication is conditional on the sign equations.
