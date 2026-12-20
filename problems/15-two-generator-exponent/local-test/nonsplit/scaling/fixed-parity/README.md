# Certificate for the exponent-240 counterexample

The two lines of [labels.txt](labels.txt) specify a character that vanishes on every bad eighth power and takes value two on the distinguished eighth power. The [earlier paper](paper.tex) constructs the finite group and proves why this character rules out every two-generated subgroup of exponent 240.

The [current manuscript](../../../../paper.pdf) uses a different set of coefficients. The checks below concern this directory’s original construction. The [earlier PDF](https://github.com/nazeeh111/open-mathematics/blob/62330fde94969b2b1e95459d97682b2e781e614c/problems/15-two-generator-exponent/paper.pdf) and its [source package](https://github.com/nazeeh111/open-mathematics/blob/62330fde94969b2b1e95459d97682b2e781e614c/problems/15-two-generator-exponent/paper-source.tar.gz) remain available. For the soluble case cited in the older manuscript, the direct reference is [Lucchini, Morigi and Shumyatsky, Theorem E](https://www.research.unipd.it/retrieve/ff98d086-e8a5-492e-8ad3-48371cc392b1/10.1515_form.2011.092.pdf#page=3).

## Replay

Compile and run the standalone checker from this directory. It needs a C++17 compiler and its standard library.

```sh
c++ -std=c++17 -O2 -Wall -Wextra -pedantic verify.cpp -o verify
./verify labels.txt
```

Expected output:

```text
3600 order-four images and 316 short bad images verified, including every kernel twist.
Target x^8 has value 2 modulo four.
```

The [checker](verify.cpp) reconstructs the field of four elements, the affine group of order 15,360 and its ten matrix planes. The first data line contains 46,080 digits modulo four, one per graph edge. The second contains 1,800 binary coefficients indexed by plane, linear part and edge type. The SHA-256 of the two-line file is `bce48f424b459933e002f0b6f2b13f5e875443dd1eda59b70d69880f330a1df7`.

## Why this covers all lifts

For a signed word ending at a bad quotient element $q$, its fourth-power chain is the sum of four translates of its path. If $q$ has order four, the square $q^2$ is a rank-one translation. In a plane containing that translation, the odd entries in every edge orbit come in pairs. In any other plane the translation exchanges two orbits with the same coefficient, whose quadratic contributions cancel. As a result the value on the fourth-power chain is a linear function of the original path. For a short bad element the fourth-power chain is even and only the linear term contributes.

For each bad image the checker computes the costs of all directed generator steps, integrates them along a spanning tree and checks the potential differences on every edge. Therefore all paths to the same image have the same cost. A direct evaluation on one path per image and on the distinguished target completes the check. The paper turns this formula into three actual permutations by assigning each edge a label in a class-two group. An independent [Python implementation](example.py) evaluates the permutations on demand. Run `python3 example.py x --repeat 8` to see the origin move four units in its scalar coordinate, or `python3 example.py --self-test` to check signed words and inverses.

## Reconstruct the search output

The [deterministic search](derive.py) uses the [seven parity cochains](../parity/README.md) and 6,500 sampled equations to produce the labels. Run from this directory in the repository:

```sh
python3 -B derive.py > regenerated.txt
cmp labels.txt regenerated.txt
```

The exhaustive replay above reads only the published labels. Its verdict is independent of how they were found.

## A smaller permutation action

The [degree computation](degree_bound.py) gives a second realization of the counterexample on $15{,}360\cdot 2^{5468}$ points. In the label group $T$, commutation of two labels is determined by the alternating polarization $L+L^{\mathsf T}$. Its binary rank is 10,930 across the 180 independent edge blocks. A maximal totally isotropic space $U$ has codimension 5,465. For each vector $u$ of a basis of $U$, choose the lift $(u,2L(u,u))$. These lifts are involutions, commute, and span a subgroup meeting the scalar subgroup $\{0\}\times\mathbf Z/8$ trivially. Use left cosets of this subgroup in place of each $T$ fiber. Right multiplication induces the permutations on cosets. All bad eighth powers still fix every point and the scalar four still moves the identity coset. Run `python3 -B degree_bound.py --blocks` for the ranks and the checked isotropic bases.
