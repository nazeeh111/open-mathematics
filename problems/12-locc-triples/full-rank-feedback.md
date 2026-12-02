# Exact two-message discrimination on the real feedback example

The real-eigenframe input with phase real part $51164507/107033232$ has **minimum message count two**. Alice has a full-rank binary POVM and Bob replies with one of six or eight outcomes. Alice reads the label. The protocol consumes one copy and no extra shared entanglement. The same optimum holds for every normalized orthogonal unitary triple within $10^{-12}$ of the center in each real and imaginary entry. This establishes the optimum for a specific open set; universal two-way success remains unresolved.

## A full-rank first measurement

Use the real frame and phase of the [zero-residual example](node-eigenlines.md). In transposed sender coordinates write Alice's effects as $E_s=(I+sH)/2$, $s=\pm1$, with $H$ traceless Hermitian. For each sign let $y_b$ be a nonnormalized Bob ray and $p_b$ its positive weight. The [rational interval verifier](feedback-chart/pencil/check_full_rank_reply.py) uses the [coupled-equation method](feedback-chart/README.md) and a [new seed](feedback-chart/pencil/full_rank_reply_seed.json). It certifies
$$
 \operatorname{tr}(U_i H U_j^*)=0,\qquad
 y_b^* U_i (I+sH) U_j^* y_b=0\quad(i\ne j),\qquad
 \sum_b p_b y_b y_b^*=I .
$$
The Frobenius norm of $H$ is strictly below one. Thus Alice can use the transposes of $E_s$ as a physical POVM with both effects positive definite. The ray equations say that Alice's remaining vectors on Bob's reported outcome are orthogonal. Measuring in a basis extending their normalized nonzero directions finishes the protocol.

The seed fixes charts and free coordinates of the two POVMs. A contraction on the moving coordinates, of real radius $10^{-8}$, supplies an exact solution. At input radius $10^{-12}$ the rational bounds for contraction and center displacement are below $0.000152$ and $4.29\cdot10^{-9}$. The identity and all weighted Bob effects lie in the six-equation trace kernel on their branch. Certified nonsingular complementary minors recover the six completeness coordinates omitted from each square system. The calculation encloses the conjugated inputs near the adjoints of the symmetric center gates. Conjugating all the local matrices of the resulting protocol gives one on the original encodings; this is a change of protocol specification.

For the lower bound, the verifier encloses all twenty projective points of the [hollow-ray section](hollow-section.md) on widened inputs and finds none fixed by adjoint. The center gates are symmetric, so the same boxes cover transposes of nearby inputs. Neither party can finish in one message. The absence of a hollow ray gives a positive error gap also for limits of one-way protocols by compactness and the binary overlap bound. The strict root certificates for both the upper and lower bounds hold throughout the stated relative neighborhood.

## Testing the rank-three first filters

The non-Hermitian trace-one idempotents of this input give four adjoint pairs. Test the two natural choices of quadrature for each pair: take $A=P+P^*$ or $A=i(P-P^*)$, then normalize its spectral endpoints to form the binary rank-three measurement in the [hollow-section construction](hollow-section.md). Changing the representative of a pair merely permutes outcomes for the imaginary quadrature. **None of these eight first measurements admits a perfect protocol with just one reply.** The full-rank protocol above establishes the distinction on the same input.

For a specified first effect $E$, refine any Bob reply effect into rank-one parts. If Alice can discriminate after the original reply, this refinement preserves the orthogonal conditional supports. A unit ray $z$ in the refinement must therefore satisfy $z^*U_i E U_j^*z=0$ for $i\ne j$. Conversely any Bob POVM made from such rays suffices. Thus the identity must belong to the positive cone of their projectors. With fewer than four rays this is impossible by rank. With exactly four it requires an orthogonal basis: the square matrix of weighted columns must be unitary. These criteria include rays with a vanishing hypothesis amplitude.

[check_oblique_reply.py](feedback-chart/pencil/check_oblique_reply.py) tests one obstructed outcome for each proposed first measurement. It certifies the defining idempotent by a contraction, encloses the effect using the exact spectral formula, then solves all six complexified bilinear reply equations on the Segre variety. For the real quadrature it uses the effect $(\lambda_+ I-A)/(\lambda_+-\lambda_-)$; for the imaginary quadrature the sign is specified in the [branch seeds](feedback-chart/pencil/oblique_reply_centers.json). Each branch has twenty distinct simple complex points. Their projective separation and adjoint pairing give the following complete real counts.

| First measurement | Admissible reply rays on the four tested branches |
| --- | --- |
| Real quadrature | 2, 2, 2, 2 |
| Imaginary quadrature | 2, 2, 4, 4 |

In each four-ray case the verifier separates a pair's inner product from zero. This rules out exact completion. It also gives a strict limiting gap: for a normalized reply ray its optimal Alice readout value is continuous, being a maximum over a compact set of three-outcome POVMs. The possible averaged pairs consisting of ray projector and readout value lie in a finite-dimensional compact convex hull. Imposing completeness gives an attained optimum, including arbitrary measurable reply outcomes. Each tested bad branch has positive probability for every input label. The same strict failure persists locally as the branch states vary. The test covers the two specified quadratures; longer continuations and other first effects have separate feasibility conditions.

Run both checkers from this problem folder with assertions enabled:

```sh
python3 feedback-chart/pencil/check_full_rank_reply.py
python3 feedback-chart/pencil/check_oblique_reply.py
```

These protocols and exclusions are verified by rational interval arithmetic and written proofs. The full protocol has not been formalized in Lean.
