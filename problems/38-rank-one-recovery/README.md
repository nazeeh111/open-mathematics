# Nineteen measurements suffice for real 6×6 rank-one recovery

**Verified prior resolution · 12 December 2026 (UTC).** Wenchang Yang and Yi Wang proved existence in [*Real matrix spaces of high minimum rank at fixed corank*](https://hexagonmath.org/2612.01101v1), posted 10 December 2026. The [verification note](verification.pdf) gives fixed coefficients and a direct proof for [entry 38](../../RESEARCH_PLAN.md#m38). It covers all real inputs of rank at most one, including zero.

[19 measurement matrices](measurements.json) · [Exact checks](measurements.py) · [LaTeX](verification.tex) · [Source archive](arxiv.tar.gz)

## Why the prior theorem applies

[Theorem 5.1, pp. 20–22](https://hexagonmath.org/pdf/2612.01101v1#page=20) uses $n=2a$ and $c=2t$. For $a=3$ and $t=2$ the degree is
$\Delta(6,4)=(15\cdot21\cdot28\cdot36)/(1\cdot3\cdot6\cdot10)=1764$.
It is even, so $M(6,4)\ge4t^2+1=17$. A nonzero matrix in such a space has **corank strictly below four**, hence rank at least three.

One can check the general-position step of their proof just in this dimension. Split real operators on $\mathbb C^3$ into complex-linear and conjugate-linear parts. The pure spaces in equation (3) of the note have dimensions nine over $\mathbb R$ and four over $\mathbb C$, respectively. Lemma 3 shows their nonzero operators have real rank at least four. This property persists on an open set of pairs of parametrizations, by compactness of the two unit spheres.

For a possible mixed intersection, rescale the first parameter to unit length and rotate one nonzero coordinate of the second to be positive real. Conjugation by scalar unitary multiplication gives every phase on the second part and fixes the first. This leaves $8+7=15$ real parameters on each of four charts. Varying the two parametrizations at those nonzero arguments reaches both full summands independently. Evaluation is therefore a submersion. The real rank-$r$ stratum has codimension $(6-r)^2$ by elimination at an invertible $r\times r$ block, at least 16 for $r\le2$. The incidence set on each chart thus has smaller dimension than the space of parametrizations and its projection has measure zero. This verifies the application of Yang and Wang's circle lemma. The note checks the particular pair in (3) separately.

## Using the measurements

The JSON is an array of 19 matrices, each given as six rows of six integers. For each matrix $M$, return $\sum_{a,b} M_{ab}X_{ab}$. The order is equation (1) followed by equation (2) of the note, taking each real part before its imaginary part. The three upper-triangular pairs are in lexicographic order. The final three pairs are $(1,2),(2,3),(3,1)$.

Write $D_r$ for matrices of rank at most $r$. Subadditivity gives $D_1-D_1\subseteq D_2$, and the reverse follows by writing a rank factorization as $u_1v_1^T-(-u_2v_2^T)$ with zero terms allowed. Thus injectivity is exactly $\ker\mathcal A\cap D_2=\{0\}$. Any 19 outputs leave at least 17 kernel dimensions. Conversely the annihilator of a 17-dimensional space has dimension 19.

The displayed measurements have rank 19. If all 400 three-row, three-column minors vanish, the real rank is at most two. In the mixed case Lemma 4 forces a quotient of a principal minor by a squared entry difference to be real. The kernel equations give either $1+i$ or $-2-3i$. The proof deals separately with zero components and selects the indices before division. The minimum rank is attained by $2E_{12}+2E_{21}+E_{24}+E_{51}$, whose minor on rows $1,2,5$ and columns $1,2,4$ is 2.

## Reproduction and scope

Run from this directory with Python 3.8 or later, using only the standard library.

```sh
python3 measurements.py
python3 measurements.py --json | cmp - measurements.json
python3 measurements.py --ternary
```

The first command reconstructs the measurements on the 36 matrix units, compares the JSON, checks the ranks by rational elimination and verifies all 323 pairings against a separately built kernel basis. It tests the rank-three example and a failure case. Replacing $q=1+i$ by $q=1$ admits the rank-two matrix $\operatorname{diag}(J,-J)$ for the all-ones $3\times3$ matrix $J$. The last command also checks 264,993 distinct outputs for all rank-at-most-one matrices with entries in $\{-1,0,1\}$. A nonzero such matrix factors over that alphabet by choosing a nonzero pivot. Fixing the first nonzero entry of the left factor to 1 removes the common sign. The all-real certificate is the proof of Theorem 2.

To rebuild in a clean directory with pdfLaTeX and Latin Modern fonts, run

```sh
mkdir build
tar -xzf arxiv.tar.gz -C build
cmp verification.tex build/verification.tex
cd build
for pass in 1 2 3
do
  SOURCE_DATE_EPOCH=1797033600 FORCE_SOURCE_DATE=1 pdflatex -no-shell-escape -halt-on-error verification.tex || exit 1
done
```

## Sources and credit

[Zhiqiang Xu, §5](https://arxiv.org/pdf/2506.17572v2#page=13) formulates the general problem. [Sidney Holden, §§5 and 7](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/a80a92e75fe1cc51c038c1cc9e572ef7860f09eb/references/holden-ra17-continuation-2026-09-13/writeup/main.tex#L438-L538) gives a lower bound of 19 and specifies the missing existence statement. That lower bound is unnecessary for sufficiency. The broader [RA-17](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/a80a92e75fe1cc51c038c1cc9e572ef7860f09eb/randomized-and-low-rank-approximation/RA-17) asks for all dimensions and ranks. A search of all 18 remote branch tips of this repository, starting from main at [3c949c3](https://github.com/nazeeh111/open-mathematics/commit/3c949c304c5c7cbe68f77486e54e9513f7a5d39a), found the question and no earlier solution here.

Yang and Wang's argument uses general position. Nazeeh Abdul-Hadi selected the question and specified the checks. OpenAI Codex derived the fixed coefficients and elementary verification, wrote the code and prepared the note. A fresh Codex reviewer independently checked the source match, proof, ranks modulo 101 and ternary test, and supplied the rank-three example. This is a written verification with exact arithmetic checks. No Lean verification or priority for the explicit coefficients is claimed.
