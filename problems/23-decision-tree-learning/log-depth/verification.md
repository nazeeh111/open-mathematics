# Evidence for the logarithmic-depth reduction

[Paper](log-depth.pdf) · [Standalone source](log-depth.tex) · [Source bundle](log-depth.tar.gz) · [Input reduction](../direct/) · [Original question](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf)

## Claim and proof boundaries

The mathematical result is an implication. A learner in the stated model would give a randomized search algorithm for exact 3-SAT in time $2^{O(m/\log m)}\operatorname{poly}(|F|)$ on $m$ variables. The negative answer assumes [Li’s Hypothesis 2.14](https://hexagonmath.org/pdf/2610.00613v2#page=11) at $C=3/4$ on general CNFs, with literal occurrences as the length measure. The search, the testing consequence and the model comparisons are proved in the paper. There is no unconditional complexity separation here.

| Requirement | Check against the reduction |
| --- | --- |
| Realizability | With a satisfying assignment there is a cover on every draw. The public target has a realizing ordinary tree of depth $k+o(k)\le 2k+1=\log_2 n$ and therefore at most $s=n$ leaves. The claimed depth holds even for adversarial bit patterns. |
| Query access | The cover enters only the proof of the small tree. The target, all four exact descriptions and every answer, including to an adaptive repeat, use the same fixed instance. The ordinary learner may ignore all extra information. |
| Distribution | Every input bit is independent and fair. A switch between the raw branch and an independent threshold balances the function. Restricting a prediction to the raw branch at most doubles its uniform error. The bound covers $1/n$ as well as the larger tolerance in Theorem 1.1. |
| Output size | Every polynomial number of explicitly written leaves fits the extraction bound eventually. Even a listed affine partition is allowed. Off-promise behavior is clocked and no SAT candidate is accepted without direct validation. |
| Success | On a satisfiable formula, a good draw has probability at least $7/8$. On each such draw, two independent calls give an accurate output with probability at least $8/9$. Three fresh samples for the first accurate output give a cover with probability at least $7/8$. The algorithm tries both outputs and all samples. The product $49/72$ exceeds $2/3$. |
| Limitations | A constant on the raw branch and the known threshold on the other already give vanishing error. This proof cannot force recovery at constant error. The refinement needs control of the free bits after conditioning. The [earlier proof](../direct/direct-sat.pdf) allows arbitrary nonlinear graph parts with a different depth tradeoff. |

The construction uses [the direct SAT paper](../direct/direct-sat.pdf), Theorem 3.2 and the light-mask restriction in Section 8. The [disjoint XOR bound](../profile/disjoint-xor.pdf), Lemma 4.2, is needed only for the cubic-dimension variation. The [mixed-depth obstruction](../direct/mixed-depth.md) concerns a particular splitting algorithm and plays no role in the reduction.

## Lean 4

The [independent statement](../barrier/lean/GateAcceptance.lean) uses actual binary coordinates and an arbitrary extra finite set of bits. A nonempty affine cell is specified by closure under ternary XOR and a pivot chart making each assignment outside the pivot set extend uniquely.

* For $q=2^{a+1}$ there exist rankings, an injective code for every bucket and subset using $q+a+1$ bits and an injective name for each slot using $2a+1$ bits. The [selection proof](../barrier/lean/Direct/Rankings.lean) and [potential bound](../barrier/lean/Direct/Short.lean) give at most $6q$ watched positions per term. The proofs are existential. Construction time and the implementation’s particular choice among tied rankings are outside this statement.
* The [binary batch](../barrier/lean/Direct/Batch.lean) has at most one passing owner. On a refined piece with protected fully determined signals, a specified owner with untouched proposal and fewer than $q^2/2$ touched positions can be forced. The proof includes the routing word and the actual signal coordinates.
* [Refinement](../barrier/lean/Direct/Refine.lean) retains existing pivots and bounds final codimension by twice the initial value. The [mass argument](../barrier/lean/Direct/RefinementMass.lean) controls points with all-one prefixes and counts completions on refined pieces.
* In [the combined theorem](../barrier/lean/Direct/BatchMass.lean), take any original cell of codimension $v$ with more than $2v$ live slots. Count its points having a zero among the first $h$ bits of every signal block. This count is at most $2^{D(q)}$ times the number of points where some live owner passes, with $D(q)=q+\log_2 q+12hq+\log_2(q^2/2)$.

The prefix qualification is essential. With $q=16$ and $h=1$, fix the 32 signal bits of one bucket high. All 128 slots may be live and $2v=64<128$. No term passes. A half-subset in the fixed bucket would require a negative there, and every other bucket uses a nonempty negative prefix there. The counted prefix event is empty as well.

The [earlier finite search theorem](../direct/verification.md) uses its own oracle and its own success count. The new one-batch proof does not formally compose three levels with that theorem. The three-level depth, DNF expansion, shared proposals, asymptotic estimates and implementation costs remain paper arguments. No formal claim of end-to-end machine time or proof of the SAT hypothesis is made.

From this directory, use the pinned toolchain and Lake. The computational checks use the Python standard library.

~~~sh
python3 -BO code/check.py
python3 -BO code/variations.py
cd ../barrier/lean
lake build Barrier Direct Profile
for f in Acceptance DirectAcceptance AdaptiveAcceptance LengthAcceptance GateAcceptance ProfileAcceptance
do
  lake env lean -DwarningAsError=true "$f.lean" || exit 1
done
lake env lean -DwarningAsError=true --run Replay.lean all
lake env lean -DwarningAsError=true --run Smoke.lean
python3 -BO reject_changes.py
~~~

The [clean Linux run](https://github.com/nazeeh111/open-mathematics/actions/runs/49512526298/job/152430682656) checked [these proof sources](https://github.com/nazeeh111/open-mathematics/tree/96972d790eb873602a7db8d6a4e03868ece60653/problems/23-decision-tree-learning/barrier/lean) and ran [this workflow](https://github.com/nazeeh111/open-mathematics/blob/96972d790eb873602a7db8d6a4e03868ece60653/.github/workflows/verify-23.yml). The checked revision and the file contents of all 121 tracked inputs under the Lean project and the three companion code directories were compared with the publication files. The result was 1,793 safe declarations replayed across 71 project modules. The only transitive axioms were <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>. The [replay](../barrier/lean/Replay.lean) excludes unsafe and partial compiler helpers. It imports the external dependencies, rejects local safe axioms and rechecks the project's safe declarations in the kernel.

All nine [negative controls](../barrier/lean/reject_changes.py) failed as intended. Two alter the one-batch conclusion, replacing the factor six by five and weakening the required live count to more than $v$. This checks that those statements cannot be obtained by simply reusing the same proof. It does not establish optimal constants. The run also repeated the direct and disjoint-XOR certificate checks, the 1,024 original smoke labels, six search or compatibility checks and 12 list comparisons.

## Finite checks

The two commands above recompute [the batch record](code/checks.json) and [the variation record](code/variations.json) and compare the bytes. The optional argument <code>--write</code> regenerates the record. The checks remain active under optimized Python.

| Check | Evidence |
| --- | --- |
| [Rankings](code/batch.py) | At $q=2,4,8$ the maximum logical widths are 4, 9, 23. All 6, 276 and 156,520 unordered pairs conflict, respectively. The $q=2,4$ tests enumerate 5 and 26,333 touched-position sets below the charge threshold. Strict negative prefixes fail on tied minima. |
| [Binary inputs](code/check.py) | All 262,144 inputs of the two-slot batch, 48 disjoint terms and 16,128 positive inputs. Each slot wins with probability $63/2048$. |
| [Balancing switch](code/oracle.py) | On a separate instance the raw probability is $315/32768$. The 82 expanded terms have maximum width 17, are pairwise incompatible and sum to mass exactly $1/2$. The checker compares 2,134 inputs including threshold boundaries. |
| [Three levels](code/check.py) | A 5,193-bit example with 116 logical signals and $h=11$. The public evaluator and the cover-based tree agreed on 1,505 queries including 240 forced activations. One deliberately crowded input gave five initial candidates, five after the first level, two after the second and one after the last. The largest observed query count was 1,900, against a bound of 6,262 that allows repeats. |
| [Affine refinement](code/affine.py) | All 26,387 nonempty affine subspaces of a six-bit cube with $h=1$, giving 54,707 final pieces and 30,432 newly fully pivotal blocks. This tests the refinement mechanics. A separate seven-step example at $h=8$ increases rank from 64 to 120. |
| [Forcing](code/check.py) | In 256 constructed affine cells the checker performs 2,607 joint activations, including all three levels. One cell already covers every element and one is exceptional. Each activation is checked against the original equations and the public oracle. |
| [Bilinear proposals](code/variations.py) | 448 and 327,680 product-character coefficients at field dimensions three and eight. All 32,760 desired combinations over 8,190 hyperplanes in a smaller example were attainable, with at least 336 witnesses. A linear control loses an entire parity class. |
| [Scales](code/variations.py) | Twelve compressed cases at grid dimensions 32, 64 and 128 check selected integer bounds. These use the illustrative choices $b=w=16H^4$. In these cases $\lfloor U/(\sqrt N\log_2 N)\rfloor$ ranges from 1,536 to 1,539, so a guessed factor 1,024 would fail. The paper allows a sufficiently large constant. |

These fixtures test the interfaces and selected inequalities. They do not instantiate the full asymptotic code or provide a learner on arbitrary inputs.

## Prior work, review and contributions

[Wang’s earlier general implication](../prior/) counts leaves. A leaf count alone permits a long verification path. Here every path, including an accepting verification path, fits the bound on depth.

[Chirag Pabbaraju, Sections 3 and 5](https://arxiv.org/pdf/2608.02533v2#page=13) supplies the signed sets and the idea of routing from a distinguished positive position to a certificate slot. The present paper gives an explicit weighted construction of the rankings and uses successive batches to reduce the full checks to one. It combines these with uniform signal blocks, an affine refinement, the balancing switch and the SAT cover construction. The [search record](../direct/literature.md) gives the sources and limitations of the novelty check.

Nazeeh Abdul-Hadi specified the research problem, the unrestricted membership-query and weakly proper output requirements, and the independent verification and publication goals. Codex developed the extensions in this paper, wrote the manuscript, Lean arguments and executable checks, and prepared the source and PDF. The cited papers and earlier project proofs supply the starting results.

Separate fresh-context AI reviews examined the construction, the resulting paper, the variations and the one-batch formal statement. An early review found that XOR with a fresh bit would need a short description of the negative set as well and proposed the independent threshold branch used here. It also identified the routing precedent. Later checks included the affine elimination argument, the range of the width gap, the parity obstruction to linear shared proposals and the prefix qualification in the Lean statement. A fresh arithmetic check reproduced the three ranking widths and counted 2, 84 and 48,776 missing conflicts under a strict-prefix mutation. These are internal checks. There has been no external peer review or arXiv submission.
