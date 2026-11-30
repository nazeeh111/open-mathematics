# Exact residual for the 250,000 focused rows

Let $A$ contain all focused sample rows and let $t$ be the target. A separating linear functional has coordinates $x$ satisfying $Ax=0$ and $tx=1$. This affine system is solvable exactly when $t$ lies outside the row span of $A$. If $t$ lies outside that span, extend a basis of the span by $t$ and choose the functional that is zero on the basis and is 1 on $t$.

[peel.cpp](peel.cpp) stores the affine equations as sparse rows over GF(4). It first looks for variables appearing in one equation. Otherwise it examines up to 32 of the shortest rows and chooses the pivot minimizing $(\text{row size}-1)(\text{column degree}-1)$ among the candidates examined. Substitution removes the pivot variable from every other equation by field row addition. Every solution of the remaining equations extends uniquely in the pivot variable by its pivot equation. This gives exact equivalence of feasibility at every completed step, even if the solver reaches a resource limit. When all equations are eliminated, the program recovers the separating functional by reverse substitution and verifies its pairings against the original input.

The 250,000-row run made 95,867 pivots and reached the coefficient guard. The residual has 87,735 equations on 218,771 active columns, with 15,723,229 nonzero coefficients. Only the unchanged target equation $x_{212}+x_0=1$ has nonzero right-hand side. Feasibility of this residual remains unresolved. The result applies to the focused sample and the certified even relations used in the field conversion. [Run record](peel.txt) · [Field conversion and sample](README.md)

## Replay

Run from this directory with Python 3 and a C++17 compiler.

```sh
python3 -B linear_rows.py --focused 250000 --seed 2049011 --binary > focused.bin
c++ -std=c++17 -O3 -Wall -Wextra peel.cpp -o peel
./peel focused.bin 3000 120 prefix-separator.txt
python3 -B peel_verify.py focused.bin 3000 prefix-separator.txt
./peel focused.bin 250000 120 full-separator.txt residual.bin
shasum -a 256 focused.bin residual.bin
```

The separator, if found, has one line per nonzero coordinate with decimal column and coefficient separated by a space. The exact field order and column coordinates are those of the input. The independent verifier uses polynomial reduction over GF(2) for field multiplication.

While processing the full sample, the solver caps the retained row coefficients at 18 million, individual pivot row support at 262,144, and the elimination phase at the requested number of seconds. The recorded run reached the coefficient guard and used 972,292,096 bytes peak resident memory on macOS. A shorter run may produce a larger exact residual.

The residual begins with ASCII `F4AFFN01`, followed by the ambient column count and number of equations. Each equation stores its number of terms, right-hand side, and coefficient words in descending column order. Each word is four times its original column number plus its nonzero field coefficient. All integers after the magic string are unsigned 32-bit little-endian words. Pivot columns and unused columns do not occur in the residual. The residual is enough to decide feasibility. A separating assignment in the original coordinates requires reverse substitution through the pivot equations or a replay that retains them.
