# Reproducing the ququart discrimination result

The [manuscript](paper/main.pdf) proves an exact finite protocol for every input. Its algebraic alternatives cover an open dense set. The proof takes limits of the **instruments** in a fixed finite tree to obtain attaining instruments for every other input. The paper also specifies an exact, potentially expensive real-algebraic feasibility procedure for exceptional algebraic inputs. Three messages deliver the label to the final receiver. An additional announcement delivers it to both parties. The optimal worst-case message count is between two and three.

## Selecting the measurements

1. Write the states as $(I\otimes U_i)\Phi_4$ and normalize the first gate to identity. Construct the three real moving planes and the bilinear forms $q,d$ of the paper. To test the one-way alternative, solve the homogeneous binary quadratic $\det(\alpha q+\beta d)=0$ for a real projective coefficient pair. A real solution supplies a left null vector; a nonzero common right null vector for the resulting two scalar forms gives the other representative. A perpendicular representative in the third plane finishes the one-way construction.
2. In the other regular case, choose the signed plane on which the two-by-two matrix pencil has negative determinants. Solve $w^T(D-kQ)w=0$ and choose the real line with $t w^TQw<0$. Alice measures the conjugate rank-two plane represented by $w,S^Tw$ or its complement. Each outcome occurs with probability $1/2$ on each label.
3. On the resulting branch Bob computes the two roots on opposite sides of zero of the quaternionic Gram cubic along the filter segment in the paper. He applies the resulting binary filter and sends its outcome. Alice measures the qubit in the perpendicular Bloch basis and sends its outcome. Bob measures the surviving mutually orthogonal vectors and reads the label.
4. For an exceptional input use the fixed-tree feasibility characterization. Introduce a local Kraus matrix for each edge and require completeness at every node. On every history with declared label $j\ne i$, impose $B_3 B_1 U_i(A_2 A_0)^T=0$, with each matrix selected by that history. Include the tree with the parties reversed if needed. These are finite polynomial equations in real and imaginary entries. The compactness proof ensures a solution for each input. Exact algebraic inputs can use real quantifier elimination; its runtime is not bounded here.

## Exact calculations

From the problem folder run the following commands with Python 3.10 or later. Both use the standard library.

```sh
python3 check_directional.py
python3 check_node_traces.py
```

The first checks the one-way discriminant at two inputs differing in a single parameter. The second reconstructs the determinant-one encoding matrices and their exterior squares at the feedback-required input, verifies the five rational quantities in the density proof, and counts the successful real lines for each pair and signed eigenspace. In particular the positive signed plane for pair $(0,1)$ has two real lines, exactly one successful in each initiating direction.

For the line census, put $P=P_t$, $D=PS^TP$, $u=\operatorname{tr}D$, $v=(u^2-\operatorname{tr}(D^2))/2$, and $K=B^TC$. On the stated fixture the two roots of $z^2-uz+v$ are distinct. At a real root $D-zP$ has rank one and its range is the opposite eigenline on the plane. Thus $t\operatorname{tr}(K(D-zP)(D-zP)^T)$ has the node's score sign, relative to the continuation threshold, for that line. Reduction modulo the quadratic leaves a linear polynomial. The sum and product of its two values count nonpositive scores with rational arithmetic. The separate five nonvanishing tests in the density argument do not require any node counts.

## Operational replay

With NumPy installed, run

```sh
python3 replay_node_protocol.py
```

This reconstructs the local Kraus operators, final qubit bases and receiver readouts for the input $(2,3,4,1,2,3,-3/2,2,-3)$ of the nine-parameter chart. It checks completeness, applies the measurement tree directly to the three original coefficient matrices $U_i/2$, and sums outcome probabilities over all eight message transcripts. On Python 3.13 with NumPy 2.5.2, the support score was 0.9778584251 and the largest entrywise error of the three-by-three label probability matrix from the identity was $1.22\times10^{-15}$. This is a floating-point implementation test. The universal proof uses exact algebra, the intermediate value theorem and compactness.

## Lean 4 scope

Use Lean 4.19.0 and mathlib v4.19.0 (commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`). From a mathlib checkout with its compiled dependencies, substitute the absolute problem-folder path below.

```sh
problem=/absolute/path/to/problems/12-locc-triples
for name in NodeWinding NodeScore SpinCrossing SpinSchur ClosedSuccess QuquartTree; do
  lake env lean "$problem/lean/mathlib/$name.lean" || exit 1
done
```

- [NodeWinding](lean/mathlib/NodeWinding.lean) proves the central two-dimensional pencil argument over the reals. For a bilinear map with no joint zero on nonzero arguments, two choices of coordinate transfers with opposite combined orientation force one pulled-back quadratic to have two independent null directions with opposite second-form signs.
- [NodeScore](lean/mathlib/NodeScore.lean) checks the oriented-area and inner-product expansions, cancellation selecting the compression eigenline, and the passage from its strict sign to the branch score.
- [SpinSchur](lean/mathlib/SpinSchur.lean) checks the quaternionic Gram cubic. [SpinCrossing](lean/mathlib/SpinCrossing.lean) proves the two-sided real root and positive-weight identities used for the conditional filter.
- [ClosedSuccess](lean/mathlib/ClosedSuccess.lean) treats the compact-parameter closure step. See its theorem statements for the hypotheses about the parameter space, equations and continuity.

- [QuquartTree](lean/mathlib/QuquartTree.lean) states the target in original physical coordinates using four-by-four complex Kraus matrices, their completeness equations and the vanishing wrong-label matrix on each branch. It proves Kraus-entry bounds, compactness of complete trees, and closedness of the exact-success input set for either initiating party. Its final theorem reduces the universal physical statement to dense coverage by inputs carrying successful trees. The paper supplies those two geometric premises.

These modules are supporting formal results. The complete theorem about physical LOCC is a mathematical proof in the paper. In particular the spin representation, transfer of perpendicular lines to a measurement basis, the full signed-plane-to-instrument construction, and density of the admissible unitary chart remain to be formalized and connected to the concrete tree. The Lean checks use no `sorry` or problem-specific axioms.

## Manuscript and provenance

From the `paper` folder run `tectonic main.tex` with a standard LaTeX bundle (or `pdflatex -halt-on-error main.tex` twice with TeX Live). References are embedded in the [LaTeX source](paper/main.tex). The supplied PDF is the compiled manuscript. This repository release is a preprint; it does not certify human peer review or arXiv submission.

Nazeeh Abdul-Hadi selected the question and specified the one-copy, entanglement, round, verification and publication requirements. OpenAI Codex developed the proof, prepared the manuscript, generated the examples and Lean checks, and performed separate agent reviews. The manuscript discloses this material assistance under the [arXiv policy for generative AI tools](https://info.arxiv.org/help/moderation/index.html).
