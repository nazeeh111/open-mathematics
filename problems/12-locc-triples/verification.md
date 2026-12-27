# Reproducing the ququart discrimination result

The [manuscript](paper/main.pdf) proves exact discrimination for every orthogonal maximally entangled triple in local dimension four. The sender may be fixed in advance. A message is one transmission of a finite classical outcome. The final receiver learns the label after at most three messages. The proof uses the original four-dimensional systems and one copy, with no extra shared entanglement.

## Source and scope

The [repository question](https://github.com/nazeeh111/open-mathematics/blob/2d0bd9b9c1e6c2d804eaedb55c5a982367384e71/RESEARCH_PLAN.md#m12) fixes local dimension four. [Nathanson](https://arxiv.org/pdf/1310.4220) asks about three orthogonal maximally entangled states and unrestricted LOCC. His Theorem 1 includes four-dimensional examples where a one-way protocol fails, and Appendix A gives two-way protocols for the examples. A bound for general measurements with positive partial transpose does not by itself construct an LOCC protocol.

[Wang et al.](https://arxiv.org/abs/1703.08773) address triples from the generalized Bell basis. [Xiong et al.](https://arxiv.org/html/2403.10969v2) discuss the general question in their introduction. [Lim](https://arxiv.org/abs/2610.04288) proves a two-message guarantee for sufficiently large local dimension as a function of the number of states. Searches on 17 and 20 December 2026 using the authors, title, LOCC discrimination, ququarts, dimension four and three classical messages located no earlier general resolution for this dimension. [Open Quantum Problems E37](https://openquantumproblems.com/p/E37) records the earlier version of this manuscript as an unrefereed claim. The search establishes no claim of priority.

The proof here gives a finite, attained protocol. It also settles the same existence question under conventions allowing limits or unbounded rounds. It leaves the other local dimensions and the optimal worst-case ququart message bound outside its scope.

## Selecting the measurements

1. Write the states as $(I\otimes U_i)\Phi_4$. Multiply all encodings on the left by $U_0^*$ and rephase to determinant one, obtaining $I,W,V$. For each $X\in\{W,V,VW^*\}$ solve $XJ(x)+J(x)X^T=0$ over $x\in\mathbb R^6$ using the skew matrices in Section 2.1. The solution space is $\mathcal M_X$. The transpose matters. In Section 5, $V^T=-V$, so the equation becomes $VJ(x)=J(x)V$. If any relative spectrum is repeated, choose perpendicular representatives in the other two spaces first. Otherwise solve $\det(\alpha q+\beta d)=0$ for a real projective coefficient pair. A real solution gives a nonzero left kernel vector. The resulting two linear forms have a common nonzero right kernel vector. Complete the perpendicular triple and use the simultaneous basis in Lemma 2.1.
2. If the pencil has no real zero, choose the sign with $t\det F<0$ in the oriented bases of Section 3. Compute the two eigenlines of $A=P_E S^T|_E$. For each unit eigenvector $w$ use the normalized orthogonal component of $S^Tw$ when $|r|<1$. At an endpoint choose the perpendicular vector $z$ by the two additional linear conditions in Section 3.3. Select the line with $t h\cdot k<0$. The transpose of the represented rank-two projection and its complement give Alice's first measurement. Each branch has probability $1/2$ on every label.
3. On each branch align the phases of the three frames as in Section 4. Choose a unit filter direction in $w^\perp$ satisfying the three real trace conditions. Bob finds zeros of the trace polynomial on opposite sides of zero. Its degree is at most three. He measures with the positive square roots of the two weighted effects and sends the outcome. Alice measures the conjugate qubit basis given by the perpendicular direction and sends her outcome. Bob projects onto the surviving orthogonal lines. Any unused orthogonal complement can be assigned to label zero.

## Exact calculations

Run these commands from the problem folder with Python 3.10 or later. Keep the local helpers in the folder and its `feedback-chart/` and `spin-continuation/` subdirectories. All four commands use only the Python standard library and these local files.

```sh
python3 check_signed_transfer.py
python3 check_endpoint_tree.py
python3 check_directional.py
python3 check_node_traces.py
```

- [Signed transfer](check_signed_transfer.py) computes both intertwining identities in ambient coordinates, and compares the coefficients of $t(\alpha(r)\beta(r)+\det F)$ after monic normalization with the characteristic polynomial of the compression. The oriented determinant is scaled by $4s_Hs_K>0$ to avoid square roots. Four rational inputs include one with nonzero skew compression and three with zero skew compression. The latter have two, one and zero endpoint eigenvalues. Each input is checked again after reversing $T$ and $R$, which exchanges the two signs while preserving the selected plane.
- [Endpoint protocol](check_endpoint_tree.py) removes irrelevant input phases in Section 5 and uses Gaussian-rational Kraus matrices. This example is locally equivalent to [Nathanson's Eq. (3)](https://arxiv.org/pdf/1310.4220#page=8) with $\omega=-i$ and $\gamma=-(3+4i)/5$. The scalar $(1+i)/2$ has squared norm $1/2$. It replaces $1/\sqrt2$ in the frame compression and the rescaled tag projection. All instruments are checked for completeness, including padded histories and terminal readouts. The code tests every wrong-label matrix for exact vanishing and computes the full probability matrix, which must be $I_3$. Eight message histories have nonzero probability on at least one label.
- [One-way discriminator](check_directional.py) checks two inputs differing in one coordinate of the [balanced chart](balanced-encodings.md). [Line census](check_node_traces.py) reconstructs the relative spectra and skew compressions and counts the successful lines at each sign for a regular input. For pair $(0,1)$ the positive plane has two real eigenlines, exactly one successful in each initiating direction.

For the line census, put $P=P_t$, $D=PS^TP$, $u=\operatorname{tr}D$, $v=(u^2-\operatorname{tr}(D^2))/2$, and $K=B^TC$. On the stated fixture the two roots of $z^2-uz+v$ are distinct. At a real root $D-zP$ has rank one and its range is the opposite eigenline on the plane. Thus $t\operatorname{tr}(K(D-zP)(D-zP)^T)$ has the node's score sign, relative to the continuation threshold, for that line. Reduction modulo the quadratic leaves a linear polynomial. The sum and product of its two values count nonpositive scores with rational arithmetic. These calculations retain the regular-input checks of the earlier density proof.

## Construct and replay a tree

The optional [direct solver](direct_protocol.py) takes a NumPy array of shape `(3,4,4)` containing the unscaled encodings $U_i$ in Bob-by-Alice order. The following commands test the solver on 64 transformed inputs, 105 generalized Bell triples and a nearly repeated spectrum, then save a complete tree for the endpoint example. Use new paths for both files.

```sh
python3 check_direct_protocol.py
python3 - <<'PY'
import numpy as np
from check_direct_protocol import fixtures

with open("example.npy", "xb") as output:
    np.save(output, fixtures()[0])
PY
python3 direct_protocol.py example.npy --output example-tree.npz
python3 - <<'PY'
import numpy as np
from direct_protocol import replay

gates = np.load("example.npy", allow_pickle=False)
with np.load("example-tree.npz", allow_pickle=False) as saved:
    tree = tuple(saved[k] for k in ("A", "B", "C", "D"))
probabilities, errors = replay(gates, tree, with_errors=True)
print(probabilities, errors)
PY
```

The arrays `A[a]`, `B[a,b]`, `C[a,b,c]` and `D[a,b,c,j]` contain the local Kraus matrices in chronological order. Alice applies `A,C` and Bob applies `B,D`. Indices $a,b,c$ are messages. Bob reads $j$ locally. Transpose every input matrix to exchange the parties.

The saved archive was reopened and replayed on the two-endpoint input. Its support norm was $0.4472135955$, and the largest probability error was below $7\times10^{-16}$. A second attempt to create the same output was rejected.

**The message count describes the numerical tree only.** The solver checks the input equations, the completeness of every local instrument, all wrong-label amplitudes and the resulting probability matrix. Replay reports the maximum absolute entrywise errors for completeness, wrong-label amplitudes and probabilities. Each must be below $2\times10^{-8}$. Near a repeated eigenvalue the solver can stop or return an approximation with fewer messages than exact discrimination requires. The exact theorem has no condition-number hypothesis.

The [regression test](check_direct_protocol.py) varies local bases, phases, party order and label order across both alternatives, including repeated spectra and vanishing skew compressions. It rejects a duplicate state, a nonunitary array, a wrong input shape, a nonfinite coefficient, a broken first instrument and a swap of the final answers. The last change preserves all completeness equations. On 17 December 2026 the numerical test produced 36 one-message trees and 28 three-message trees. The maximum probability residual was $2.0\times 10^{-15}$. A separate loop tests the $\binom{15}{2}=105$ Weyl triples containing the identity, all with one message. These represent every generalized Bell triple up to a common Weyl translation, phases and labeling. The largest residual in this loop was $3.11\times 10^{-15}$.

The final case illustrates the limit of this test. Take [Nathanson's Eq. (3)](https://arxiv.org/pdf/1310.4220#page=8) with $\omega=\exp(i\,10^{-9})$ and $\gamma=(5+12i)/13$. The phases and their ratio are nonreal, so Section III B rules out exact one-way discrimination. With Python 3.12.16 and NumPy 2.3.5 the solver returned a numerical one-message tree with maximum wrong-label amplitude $6.25\times10^{-11}$. The regression independently recomputes the amplitudes using $(C_{abc}A_a)\otimes(D_{abcj}B_{ab})$ and checks the reported error. Exact feasibility and optimal message counts require separate proofs.

A separate earlier replay uses the regular input only. With NumPy installed, run

```sh
python3 replay_node_protocol.py
```

This reconstructs the local Kraus operators, final qubit bases and receiver readouts for the input $(2,3,4,1,2,3,-3/2,2,-3)$ of the nine-parameter chart. It checks completeness, applies the measurement tree directly to the three original coefficient matrices $U_i/2$, and sums outcome probabilities over all eight message transcripts. On Python 3.12.16 with NumPy 2.3.5, the support score was 0.9778584251 and the largest entrywise error of the three-by-three label probability matrix from the identity was $1.22\times10^{-15}$. This is a floating-point implementation test. The construction for arbitrary inputs uses exact algebra, elementary spectral theory and the intermediate value theorem.

## Lean 4 verification

The [entry module](lean/mathlib/AcceptanceDirect.lean) proves `LOCC.amplitudes_discriminated` from arbitrary complex probability amplitudes. The hypotheses say Alice's reduced density is $I/4$ for each state and all off-diagonal inner products vanish. It derives normalization and an exact protocol for each choice of first sender. The only inputs are these state data and equations.

The [operational predicate](lean/mathlib/Born.lean) quantifies actual four-by-four complex Kraus matrices depending on the previous messages, with a completeness equation at every local node. For each input label and each reported label, the sum of squared terminal amplitudes over histories is exactly the corresponding entry of the identity matrix. The [original target](lean/mathlib/QuquartTree.lean), `LOCC.QuquartTree.UniversalExactTree`, is also a theorem via `LOCC.Six.ququart_LOCC`. The constructive cases include all singular and repeated-spectrum cases.

Two Lean checks exercise the domain. The [control file](lean/mathlib/MeasurementControls.lean) proves the input equations for three generalized Bell states and proves that the operational success condition forces distinct encodings. The entry module derives exact protocols in both directions for the Bell triple and rules out perfect readout for a repeated state.

The [Lean guide](lean/mathlib/README.md) maps the proof to the manuscript. From the problem directory with Lean 4.19.0 available through Elan, run

```sh
cd lean/mathlib
lake exe cache get
lake env python3 verify_direct.py
```

The project pins mathlib v4.19.0 at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The [verification script](lean/mathlib/verify_direct.py) checks the Lean version and all nine dependency revisions. It compiles the entire local import closure of the entry module in a fresh directory, one module at a time, treating warnings as errors. The entry module rejects any transitive axiom beyond `propext`, `Classical.choice` and `Quot.sound`. A [separate pass](lean/mathlib/ReplayDirect.lean) extracts all logical dependencies of the four headline theorems and both controls, rejects unsafe and partial constants and other axioms, and replays the proof terms in a fresh Lean kernel environment. Python and the numerical experiments supply no mathematical premises.

### Checked revision

The [clean build and kernel replay](lean/mathlib/verification.txt) ran on arm64 macOS with Lean 4.19.0 (`6caaee842e94`) and previously compiled dependencies at the pinned revisions. All 44 local proof modules passed with warnings treated as errors. The fresh kernel checked 30,384 declarations for the following results.

- `LOCC.amplitudes_discriminated`
- `LOCC.ququart_discrimination`
- `LOCC.Six.both_initiators`
- `LOCC.Six.ququart_LOCC`
- `LOCC.bell_protocols`
- `LOCC.duplicate_impossible`

The logical closure contained exactly three axioms, `propext`, `Classical.choice` and `Quot.sound`. The verifier reports the following SHA-256 for the local proof inputs, replay program, verification script and version files. The digest excludes the manuscript and reference notes.

`a0bd1472d92245884edaf38e1bcb5cc84ca3677beb48cce9c03d9037444a75ed`

The build sandbox kept an empty temporary directory. The verifier checked that all generated files had been removed.

## Manuscript

From the `paper` folder run `tectonic main.tex` with a standard LaTeX bundle (or `pdflatex -halt-on-error main.tex` twice with TeX Live). References are embedded in the [LaTeX source](paper/main.tex). The supplied PDF is the compiled manuscript. The repository release is an unrefereed preprint.

## Publication record

The direct Lean sources and the transcript are unchanged from [the proof commit](https://github.com/nazeeh111/open-mathematics/commit/993f1253fe8b7e8a3e478300c5d04058e51efe1f). The preprint edition includes the following paragraph immediately before the bibliography. It records the research tools used to produce this work.

~~~tex
\paragraph{Research tools.}
OpenAI Codex assisted in deriving the direct argument, developing the Lean proofs, testing the construction and preparing this manuscript.
~~~
