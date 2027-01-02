"""Negative controls for the independent Lean consumers and the axiom audit.

Run from a successful build of Barrier, Direct and Profile. All altered
sources are transient copies. This script never edits the checked files.
"""
from pathlib import Path
import subprocess
from tempfile import NamedTemporaryFile


BASE = Path(__file__).resolve().parent
TYPE_ERROR = "type mismatch"


def reject(name, old, new, expected, args=()):
    original = (BASE / name).read_text()
    if original.count(old) != 1:
        raise RuntimeError(f"the intended mutation in {name} is no longer unique")
    with NamedTemporaryFile("w", suffix=".lean", prefix="Mutation",
                            dir=BASE, encoding="utf-8") as tmp:
        tmp.write(original.replace(old, new))
        tmp.flush()
        candidate = Path(tmp.name)
        flags = ["--run"] if args else []
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true",
             *flags, str(candidate), *args],
            cwd=BASE, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
    if result.returncode == 0 or expected not in result.stdout:
        raise RuntimeError(f"unexpected result in {name}\n{result.stdout[-3000:]}")
    print(f"{name} rejected {old} -> {new} ({expected})")


if __name__ == "__main__":
    for source in ("DirectAcceptance.lean", "AdaptiveAcceptance.lean", "LengthAcceptance.lean"):
        reject(source, "22 * Fintype.card", "28 * Fintype.card", TYPE_ERROR)
    reject("LengthAcceptance.lean", "w^4 * (Nat.log 2 L + 1)^3 < L^4",
           "w^4 * (Nat.log 2 L + 1)^3 < L^3", TYPE_ERROR)
    reject("LengthAcceptance.lean", "C*d^4 ≤ j", "C*d^3 ≤ j", TYPE_ERROR)
    reject("GateAcceptance.lean", "let w := 6*", "let w := 5*", TYPE_ERROR)
    reject("GateAcceptance.lean", "2*S.card < live.card", "S.card < live.card", TYPE_ERROR)
    reject("ProfileAcceptance.lean", "47 * Fintype.card", "65 * Fintype.card", TYPE_ERROR)
    reject("LearnAcceptance.lean", "3 * Fintype.card (Seeds n w)", "5 * Fintype.card (Seeds n w)", TYPE_ERROR)
    reject("LearnAcceptance.lean", "≤ w*w ∧", "≤ w ∧", TYPE_ERROR)
    reject("LearnAcceptance.lean", "(Q z).cost ≤", "(Q z).cost <",
           TYPE_ERROR)
    reject("ExactAcceptance.lean", "2*height (out r) ≤ w*(w+1)",
           "2*height (out r) ≤ w*w", TYPE_ERROR)
    reject("WindowAcceptance.lean", "2^D ≤ 4 * Fintype.card H",
           "2^D ≤ 2 * Fintype.card H", TYPE_ERROR)
    reject("WindowAcceptance.lean", "2^(1152*k) *", "2^(1024*k) *", TYPE_ERROR)
    reject("NormalAcceptance.lean", "22 * Fintype.card", "28 * Fintype.card", TYPE_ERROR)
    reject("NormalAcceptance.lean", "h.terms.length ≤ n^r",
           "h.terms.length ≤ n^(r+1)", TYPE_ERROR)
    reject("JointAcceptance.lean", "16 * (univ.filter", "32 * (univ.filter", TYPE_ERROR)
    reject("JointAcceptance.lean", "let D := q*k", "let D := q*(k+1)", TYPE_ERROR)
    reject("PrimeAcceptance.lean", "(out r).card ≤ (2*w)^w",
           "(out r).card ≤ w^w", TYPE_ERROR)
    reject("PrimeAcceptance.lean", "T.card ≤ w ∧ f x = true",
           "T.card ≤ w+1 ∧ f x = true", TYPE_ERROR)
    reject("RankAcceptance.lean", "B.card ≤ g →", "B.card ≤ g+1 →", TYPE_ERROR)
    reject("RankAcceptance.lean", "S.card ≤ 3*(Nat.log 2 J+1)",
           "S.card ≤ Nat.log 2 J+1", TYPE_ERROR)
    reject("PredicateAcceptance.lean", "7*Fintype.card", "10*Fintype.card", TYPE_ERROR)
    reject("PredicateAcceptance.lean", "(inputs i).card ≤ a",
           "(inputs i).card ≤ a+1", TYPE_ERROR)
    reject("PredicateAcceptance.lean", "8*bad.card", "16*bad.card", TYPE_ERROR)
    reject("WeightAcceptance.lean", "1/((a:ℝ)+2)", "1/((a:ℝ)+1)", TYPE_ERROR)
    reject("WeightAcceptance.lean", "A.card ≤ (a+2)^t", "A.card ≤ (a+1)^t", TYPE_ERROR)
    reject("WeightAcceptance.lean", "(P u).card = a ∧", "(P u).card = a+1 ∧", TYPE_ERROR)
    reject("FlowAcceptance.lean", "z.1.card ≤ p.1.card+9",
           "z.1.card ≤ p.1.card+8", TYPE_ERROR)
    reject("FlowAcceptance.lean", "2*(a+3)^t) ∧", "2*(a+2)^t) ∧", TYPE_ERROR)
    reject("FlowAcceptance.lean", "(2*Fintype.card I+1)^9",
           "(2*Fintype.card I+1)^8", TYPE_ERROR)
    reject("FlowAcceptance.lean", "P.card ≤ t ∧ IsPrime",
           "P.card ≤ t+1 ∧ IsPrime", TYPE_ERROR)
    reject("DepthAcceptance.lean", "Z b a v T.run ≤ extremal a v d) ∧",
           "Z b a v T.run ≤ extremal a v (d-1)) ∧", TYPE_ERROR)
    reject("DepthAcceptance.lean", "2*(1+2/(k:ℝ))",
           "2*(1+1/(k:ℝ))", TYPE_ERROR)
    reject("DepthAcceptance.lean", "Fintype.card (Fin t → Fin k) = k^t",
           "Fintype.card (Fin t → Fin k) = k^(t+1)", TYPE_ERROR)
    reject("DepthAcceptance.lean", "howMany T.run x ≤ seq j)",
           "howMany T.run x ≤ seq j - 1)", TYPE_ERROR)
    reject("DepthAcceptance.lean", "(howMany T.run x:ℝ)+1 ≤",
           "(howMany T.run x:ℝ)+2 ≤", TYPE_ERROR)
    reject("OverlapAcceptance.lean", "3 * Fintype.card (Coins n d)",
           "4 * Fintype.card (Coins n d)", "failed to unify")
    reject("OverlapAcceptance.lean", "≤ B ∧",
           "≤ B - 1 ∧", TYPE_ERROR)
    reject("OverlapAcceptance.lean", "(A x).card ≤ t)",
           "(A x).card ≤ t+1)", TYPE_ERROR)
    reject("OverlapAcceptance.lean", "(S j).card ≤ w)",
           "(S j).card ≤ w+1)", TYPE_ERROR)
    reject("OverlapAcceptance.lean", "2^(2*B)) ∧",
           "2^B) ∧", TYPE_ERROR)
    reject("OverlapAcceptance.lean", "(k+1)^(k+1)/k^k",
           "(k+1)^k/k^k", TYPE_ERROR)
    reject("OverlapAcceptance.lean", "((U ∩ F) ∪ B).card * 2^v",
           "(U ∩ F).card * 2^v", TYPE_ERROR)
    reject("PoolAcceptance.lean", "d*B.card ≤ 5*S.card",
           "d*B.card ≤ 3*S.card", TYPE_ERROR)
    reject("PoolAcceptance.lean", "8*S.card ≤ d*N",
           "S.card ≤ d*N", "application type mismatch")
    reject("PoolAcceptance.lean", "∀ A ⊆ L \\ B, A.card ≤ N",
           "∀ A ⊆ L \\ B, A.card ≤ N+1", "application type mismatch")
    reject("PoolAcceptance.lean", "limit : A.card ≤ N",
           "limit : A.card ≤ N+1", "application type mismatch")
    reject("PoolAcceptance.lean", "(A.card + 1 - 2^a)*m",
           "(A.card + 2 - 2^a)*m", TYPE_ERROR)
    reject("StabilityAcceptance.lean", "d*2^n ≤ (A.card+1-2^a)*m + t",
           "d*2^n ≤ (A.card+2-2^a)*m + t", TYPE_ERROR)
    reject("StabilityAcceptance.lean", "2^b*(2^a*t) < 2^n",
           "2^b*t < 2^n", TYPE_ERROR)
    reject("StabilityAcceptance.lean", "total f + k*2^n",
           "total f + (k+1)*2^n", TYPE_ERROR)
    reject("StabilityAcceptance.lean", "2*2^n ≤ 3*",
           "2*2^n ≤ 2*", TYPE_ERROR)
    reject("StabilityAcceptance.lean", "height T ≤ d+a ∧ (∀ x,",
           "height T ≤ d+a-1 ∧ (∀ x,", TYPE_ERROR)
    reject("StabilityAcceptance.lean", "P.cost ≤ Q.cost",
           "P.cost < Q.cost", TYPE_ERROR)
    reject("StabilityAcceptance.lean", ".card * 2^S.card",
           ".card * 2^(S.card-1)", TYPE_ERROR)
    reject("WeakAcceptance.lean", "s*M.card ≤",
           "s*M.card <", TYPE_ERROR)
    reject("WeakAcceptance.lean", "(2:ℤ)^(s*S.card)",
           "(2:ℤ)^(s*S.card+1)", TYPE_ERROR)
    reject("WeakAcceptance.lean", "else 0| ≤ (2:ℤ)^t",
           "else 0| < (2:ℤ)^t", TYPE_ERROR)
    reject("WeakAcceptance.lean", "(1-1/(4*2^W))",
           "(1-1/(3*2^W))", TYPE_ERROR)
    reject("WeakAcceptance.lean", "Fintype.card X * (2 * v)",
           "Fintype.card X * (3 * v)", TYPE_ERROR)
    reject("WeakAcceptance.lean", "(big : L*d < S.card)",
           "(big : L*d ≤ S.card)", TYPE_ERROR)
    reject("BandAcceptance.lean", "L.leaves ≤ 2^(t*Direct.Band.height T)",
           "L.leaves < 2^(t*Direct.Band.height T)", TYPE_ERROR)
    reject("BandAcceptance.lean", "2*(2:ℚ)^(Fintype.card I)",
           "3*(2:ℚ)^(Fintype.card I)", TYPE_ERROR)
    reject("BandAcceptance.lean", "< H^t*(r+1)",
           "≤ H^t*(r+1)", TYPE_ERROR)
    reject("BandAcceptance.lean", "8192*P.card",
           "4096*P.card", TYPE_ERROR)
    reject("BandAcceptance.lean", "a ≤ 64*(P ∩ view i).card",
           "a ≤ 128*(P ∩ view i).card", TYPE_ERROR)
    reject("BandAcceptance.lean", "j ≤ 2 := by",
           "j ≤ 1 := by", TYPE_ERROR)
    reject("BandAcceptance.lean", "3^t*d < 2^t*m",
           "3^t*d ≤ 2^t*m", TYPE_ERROR)
    reject("BandAcceptance.lean", ".card * 2^L ≤",
           ".card * 2^(L+1) ≤", TYPE_ERROR)
    reject("PeakAcceptance.lean", "L.leaves ≤ 2^(t*Direct.Band.height T)",
           "L.leaves < 2^(t*Direct.Band.height T)", TYPE_ERROR)
    reject("PeakAcceptance.lean", "2*(2:ℚ)^(Fintype.card I)",
           "3*(2:ℚ)^(Fintype.card I)", TYPE_ERROR)
    reject("PeakAcceptance.lean", "d : x.a < x.b",
           "d : x.a ≤ x.b", TYPE_ERROR)
    reject("PeakAcceptance.lean", "≤ 2*(∑ i ∈ range n, 2^i*B i)",
           "≤ (∑ i ∈ range n, 2^i*B i)", TYPE_ERROR)
    reject("PeakAcceptance.lean", "cap : S.card*w < k",
           "cap : S.card ≤ k", TYPE_ERROR)
    reject("PeakAcceptance.lean", "(4/3 : ℚ)^f",
           "(5/3 : ℚ)^f", TYPE_ERROR)
    reject("PeakAcceptance.lean", "2^f * (S.filter",
           "2^(f+1) * (S.filter", TYPE_ERROR)
    reject("PeakAcceptance.lean", "i+H ≤ j",
           "i+H < j", TYPE_ERROR)
    reject("PeakAcceptance.lean", "2^d ≤ T.leaves",
           "2^(d+1) ≤ T.leaves", TYPE_ERROR)
    reject("FirstAcceptance.lean", "(n-bits h).choose d",
           "(n-bits h).choose (d+1)", TYPE_ERROR)
    reject("FirstAcceptance.lean", "(region o i).card m ≤ limit",
           "(region o i).card m < limit", TYPE_ERROR)
    reject("FirstAcceptance.lean", "Algebra.cell o i).card m",
           "Algebra.cell o i).card (m+1)", TYPE_ERROR)
    reject("FirstAcceptance.lean", "m = limit n d m :=",
           "m = limit n d m + 1 :=", TYPE_ERROR)
    reject("FirstAcceptance.lean", "J ≤ covered o T",
           "J < covered o T", TYPE_ERROR)
    reject("FirstAcceptance.lean", "V.card ≤ limit n d m",
           "V.card < limit n d m", TYPE_ERROR)
    reject("FirstAcceptance.lean", "V.card = limit n d m",
           "V.card = limit n d m + 1", TYPE_ERROR)
    reject("FirstAcceptance.lean", "W.card ≤ k ∧",
           "W.card < k ∧", TYPE_ERROR)
    reject("FirstAcceptance.lean", "^A.card * chance",
           "^(A.card+1) * chance", TYPE_ERROR)
    reject("FirstAcceptance.lean", " ≤ (chance p S E)^j",
           " ≤ (chance p S E)^(j+1)", TYPE_ERROR)
    reject("FirstAcceptance.lean", "≤ ((L : ℚ)^q)^j",
           "< ((L : ℚ)^q)^j", TYPE_ERROR)
    reject("FirstAcceptance.lean", "a ≤ i → i < b → w i = 0",
           "a ≤ i → i ≤ b → w i = 0", TYPE_ERROR)
    reject("ExplainAcceptance.lean", "2^l * Walk.failure",
           "2^(l+1) * Walk.failure", TYPE_ERROR)
    reject("ExplainAcceptance.lean", "(4*2^d)",
           "(3*2^d)", TYPE_ERROR)
    reject("ExplainAcceptance.lean", "^(d+1-1-S.card)",
           "^(d+1-2-S.card)", TYPE_ERROR)
    reject("ExplainAcceptance.lean", "2^(2+t+S.card+T.card)",
           "2^(1+t+S.card+T.card)", TYPE_ERROR)
    reject("ExplainAcceptance.lean", "(U.misses S).card ≤ 2",
           "(U.misses S).card ≤ 1", TYPE_ERROR)
    reject("ExplainAcceptance.lean", "3 ≤ (V.misses S).card",
           "4 ≤ (V.misses S).card", TYPE_ERROR)
    reject("ExplainAcceptance.lean", "T.card < 2*t",
           "T.card < t", TYPE_ERROR)
    reject("ExplainAcceptance.lean", "x 0 < 2^b",
           "x 0 ≤ 2^b", TYPE_ERROR)
    reject("ExplainAcceptance.lean", "12*u ≤ V.card",
           "11*u ≤ V.card", TYPE_ERROR)
    reject("ExplainAcceptance.lean", "2^(3*t-t/16)",
           "2^(3*t)", TYPE_ERROR)
    reject("ExplainAcceptance.lean", "rows.card ≤ 85",
           "rows.card ≤ 84", TYPE_ERROR)
    reject("ExplainAcceptance.lean", "(V.misses S).card < k",
           "(V.misses S).card + 1 < k", TYPE_ERROR)
    reject("ExplainAcceptance.lean", "T.card ≤ 4*s",
           "T.card ≤ 3*s", TYPE_ERROR)
    reject("ExplainAcceptance.lean", "^d) < Fintype.card I ^ d",
           "^d) ≤ Fintype.card I ^ d", TYPE_ERROR)
    reject("AnchorAcceptance.lean", "t.leaves = 27",
           "t.leaves = 26", TYPE_ERROR)
    reject("AnchorAcceptance.lean", "(p a).card = 5",
           "(p a).card = 4", TYPE_ERROR)
    reject("AnchorAcceptance.lean", " 2^20 < ratMass",
           " 2^19 < ratMass", TYPE_ERROR)
    reject("AnchorAcceptance.lean", "then 2^j",
           "then 3^j", TYPE_ERROR)
    reject("AnchorAcceptance.lean", "(2/3:ℚ)^d :=\n  truncate",
           "(1/2:ℚ)^d :=\n  truncate", TYPE_ERROR)
    reject("AnchorAcceptance.lean", "followsOne t a y z d → difficult t d",
           "followsOne t a y z d → difficult t (d+1)", TYPE_ERROR)
    reject("AnchorAcceptance.lean", "6*d ≤ U.card",
           "5*d ≤ U.card", TYPE_ERROR)
    reject("AnchorAcceptance.lean", "trials I * 2^d)",
           "trials I * 2^(d-1))", TYPE_ERROR)
    reject("AnchorAcceptance.lean", "within n (trained K t d n a) := train_depth",
           "within (n-1) (trained K t d n a) := train_depth", TYPE_ERROR)
    reject("AnchorAcceptance.lean", "(quota : (d-1)^k * m < d^k)",
           "(quota : (d-1)^k * m ≤ d^k)", TYPE_ERROR)
    reject("AnchorAcceptance.lean", "(3 * (t.leaves : ℚ)",
           "(2 * (t.leaves : ℚ)", TYPE_ERROR)
    reject("AnchorAcceptance.lean", "toss n k := scarce_bound",
           "toss n (k-1) := scarce_bound", TYPE_ERROR)
    reject("AnchorAcceptance.lean", "/ trials I ≤ 1/64",
           "/ trials I ≤ 1/512", TYPE_ERROR)
    reject("AnchorAcceptance.lean", "U.card < 6*d → cf f U = cf g U",
           "U.card < 5*d → cf f U = cf g U", TYPE_ERROR)
    reject("FanAcceptance.lean", "= 9 * 3",
           "= 9 * 2", TYPE_ERROR)
    reject("FanAcceptance.lean", "= 4 * 3",
           "= 5 * 3", TYPE_ERROR)
    reject("FanAcceptance.lean", "= (c.choose k : ℝ)",
           "= (c.choose k : ℝ) + 1", TYPE_ERROR)
    reject("FanAcceptance.lean", "(2:ℝ)^q ≤ B^2",
           "(3:ℝ)^q ≤ B^2", TYPE_ERROR)
    reject("FanAcceptance.lean", "a ≤ q + w + if c = 0 then 1 else 0",
           "a ≤ q + w", TYPE_ERROR)
    reject("FanAcceptance.lean", "a ps.length q + w) ≤ N^2",
           "a ps.length q + w + 1) ≤ N^2", TYPE_ERROR)
    reject("FanAcceptance.lean", "q+1+a ≤ 5*weight",
           "q+1+a ≤ 4*weight", TYPE_ERROR)
    reject("FanAcceptance.lean", "(3/4:ℚ)^(3*",
           "(3/4:ℚ)^(2*", TYPE_ERROR)
    reject("FanAcceptance.lean", "≤ (t.leaves : ℝ)",
           "< (t.leaves : ℝ)", TYPE_ERROR)
    reject("FanAcceptance.lean", "stake a x n t ≤ scale I n",
           "stake a x n t ≤ scale I n / 2", TYPE_ERROR)
    reject("FanAcceptance.lean", "≤ 2^r * scale I n",
           "≤ 1^r * scale I n", TYPE_ERROR)
    reject("FanAcceptance.lean", "let n := 3*(1+10*k+m)",
           "let n := 2*(1+10*k+m)", TYPE_ERROR)
    reject("FanAcceptance.lean", "(trim n t).leaves ≤ 2^n",
           "(trim n t).leaves ≤ 1^n", TYPE_ERROR)
    reject("FanAcceptance.lean", "loss (trim n t) u ≤ (Fintype.card (Input I) : ℚ) * e",
           "loss (trim n t) u ≤ (Fintype.card (Input I) : ℚ) * (e/2)", TYPE_ERROR)
    reject("FanAcceptance.lean", "let d := 3*(1+10*k+m)",
           "let d := 0*(1+10*k+m)", TYPE_ERROR)
    reject("CompareAcceptance.lean", "(terms f).card ≤ t.leaves",
           "(terms f).card < t.leaves", TYPE_ERROR)
    reject("CompareAcceptance.lean", "observed K i j :=",
           "observed K j i :=", TYPE_ERROR)
    reject("CompareAcceptance.lean", "≤ t.leaves^(Fintype.card J)",
           "< t.leaves^(Fintype.card J)", TYPE_ERROR)
    reject("CompareAcceptance.lean", "Fintype.card L ≤ 2^d * t.leaves",
           "Fintype.card L ≤ 2^d", TYPE_ERROR)
    reject("CompareAcceptance.lean", "↔ ends f b V j X",
           "↔ ends f (!b) V j X", TYPE_ERROR)
    reject("CompareAcceptance.lean", "peaks f (full f) π bound :=",
           "peaks f (full f) π 0 :=", TYPE_ERROR)
    reject("CompareAcceptance.lean", "¬ peaks f (full f) π q",
           "¬ peaks f (full f) π (q+1)", TYPE_ERROR)
    reject("CompareAcceptance.lean", "* 2^(S.card+1)",
           "* 2^(S.card+2)", TYPE_ERROR)
    reject("CompareAcceptance.lean", "(locations t false).card * (locations t true).card",
           "(locations t false).card * (locations t false).card", TYPE_ERROR)
    reject("CompareAcceptance.lean", "2 * (∑ x, corr t j A x)",
           "3 * (∑ x, corr t j A x)", TYPE_ERROR)
    reject("CompareAcceptance.lean", "B.card + 1 ≤ uses j t",
           "B.card + 2 ≤ uses j t", TYPE_ERROR)
    reject("CompareAcceptance.lean", "2 * errors P t u + K",
           "3 * errors P t u + K", TYPE_ERROR)
    reject("CompareAcceptance.lean", "≤ value w P t :=",
           "< value w P t :=", TYPE_ERROR)
    reject("CompareAcceptance.lean", "result.leaves ≤ s ∧",
           "result.leaves < s ∧", TYPE_ERROR)
    reject("CompareAcceptance.lean", "(s*K) + 4*Z",
           "(s*K) + 3*Z", TYPE_ERROR)
    reject("CrownAcceptance.lean", "moduleOn f T → j ∈ T",
           "moduleOn f T → j ∉ T", TYPE_ERROR)
    reject("CrownAcceptance.lean", "Compare.minimal f b C ∧ C ∉ K",
           "Compare.minimal f b C ∧ C ∈ K", TYPE_ERROR)
    reject("CrownAcceptance.lean", "≤ (pivotalPairs L R).card",
           "< (pivotalPairs L R).card", TYPE_ERROR)
    reject("CrownAcceptance.lean", "P ∩ N ⊆ A :=",
           "P ∪ N ⊆ A :=", TYPE_ERROR)
    reject("CrownAcceptance.lean", "2 * V f ≤ t.leaves",
           "3 * V f ≤ t.leaves", TYPE_ERROR)
    reject("CrownAcceptance.lean", "U b f = 1 ↔ box f b",
           "U b f = 1 ↔ box f (!b)", TYPE_ERROR)
    reject("CrownAcceptance.lean", "V J * (V (Q false) + V (Q true)) ≤ V f",
           "V J * (V (Q false) + V (Q true)) < V f", TYPE_ERROR)
    reject("CrownAcceptance.lean", "2 * V (Q b) ≤ U b f",
           "3 * V (Q b) ≤ U b f", TYPE_ERROR)
    reject("CrownAcceptance.lean", "2 * bank J ≤ bank f",
           "3 * bank J ≤ bank f", TYPE_ERROR)
    reject("CrownAcceptance.lean", "paid f (chooseCost m n)",
           "¬ paid f (chooseCost m n)", TYPE_ERROR)
    reject("CrownAcceptance.lean", "paid f (n+m) :=",
           "paid f (n+m+1) :=", TYPE_ERROR)
    reject("CrownAcceptance.lean", "(opposite J b) f :=",
           "(opposite J (!b)) f :=", TYPE_ERROR)
    reject("CrownAcceptance.lean", "paid f (spent l+t) :=",
           "¬ paid f (spent l+t) :=", TYPE_ERROR)
    reject("CrownAcceptance.lean", "paid f (spent l+t+1) :=",
           "¬ paid f (spent l+t+1) :=", TYPE_ERROR)
    reject("CrownAcceptance.lean", "(Fan.trim d t).leaves ≤ 2^d",
           "(Fan.trim d t).leaves < 2^d", TYPE_ERROR)
    reject("CrownAcceptance.lean", "Fan.loss (Fan.trim d t) u ≤",
           "Fan.loss (Fan.trim d t) u <", TYPE_ERROR)
    reject("TollAcceptance.lean", "A ∈ K :=\n  Toll.complete",
           "A ∉ K :=\n  Toll.complete", TYPE_ERROR)
    reject("TollAcceptance.lean", "R.card ≤ K.card",
           "R.card < K.card", TYPE_ERROR)
    reject("TollAcceptance.lean", "∃ v w, varied w",
           "∃ v w, ¬ varied w", TYPE_ERROR)
    reject("TollAcceptance.lean", "Q (!t) = Crown.flat (!t)",
           "Q (!t) = Crown.flat t", TYPE_ERROR)
    reject("TollAcceptance.lean", "incurs b c n :=",
           "¬ incurs b c n :=", TYPE_ERROR)
    reject("TollAcceptance.lean", "(zeros q).card ≤ k * V q",
           "(zeros q).card < k * V q", TYPE_ERROR)
    reject("TollAcceptance.lean", "budget q (costs g) ≤ 2*k*V f",
           "budget q (costs g) ≤ k*V f", TYPE_ERROR)
    reject("TollAcceptance.lean", "total q ∅ a ≤ (2*k*V f)^9",
           "total q ∅ a < (2*k*V f)^9", TYPE_ERROR)
    reject("TollAcceptance.lean", "V (g p)^9 ≤ (2*k*V f)^9",
           "V (g p)^9 < (2*k*V f)^9", TYPE_ERROR)
    reject("TollAcceptance.lean", "∃ i, Focus q k p Y Z a i",
           "¬ ∃ i, Focus q k p Y Z a i", TYPE_ERROR)
    reject("TollAcceptance.lean", "falling (2*k) (reserve q p Y a) (reserve q p Y (debit a i))",
           "¬ falling (2*k) (reserve q p Y a) (reserve q p Y (debit a i))", TYPE_ERROR)
    reject("TollAcceptance.lean", "n ≤ limit k (reserve q p ∅ a)",
           "n < limit k (reserve q p ∅ a)", TYPE_ERROR)
    reject("TollAcceptance.lean", "n ≤ allot k * rounds",
           "n < allot k * rounds", TYPE_ERROR)
    reject("TollAcceptance.lean", "paid f (billed k (n+m)) :=",
           "¬ paid f (billed k (n+m)) :=", TYPE_ERROR)
    reject("TollAcceptance.lean", "paid f (u + billed k (n+m))",
           "¬ paid f (u + billed k (n+m))", TYPE_ERROR)
    reject("TollAcceptance.lean", "v+w ≤ scale k^(n+1)",
           "v+w < scale k^(n+1)", TYPE_ERROR)
    reject("TollAcceptance.lean", "(Fan.trim d t).leaves ≤ 2^d",
           "(Fan.trim d t).leaves < 2^d", TYPE_ERROR)
    reject("TollAcceptance.lean", "Fan.loss (Fan.trim d t) u ≤",
           "Fan.loss (Fan.trim d t) u <", TYPE_ERROR)
    reject("TollAcceptance.lean", "budget q (costs g) ≤ k * U false f",
           "budget q (costs g) < k * U false f", TYPE_ERROR)
    reject("TollAcceptance.lean", "* prices N) ≤ m * U false f",
           "* prices N) < m * U false f", TYPE_ERROR)
    reject("TollAcceptance.lean", "(costs g) ≤ m * (2*n)",
           "(costs g) < m * (2*n)", TYPE_ERROR)
    reject("TollAcceptance.lean", "(Toll.up prices p) (n - prices {p})",
           "(Toll.up prices p) (n - prices {p} - 1)", TYPE_ERROR)
    reject("TollAcceptance.lean", "↔ separate q (tallest u n)",
           "↔ ¬ separate q (tallest u n)", TYPE_ERROR)
    reject("TollAcceptance.lean", "→ q x = x i :=",
           "→ q x ≠ x i :=", TYPE_ERROR)
    reject("TollAcceptance.lean", "(∑ i ∈ A, V (g i)) ≤ n",
           "(∑ i ∈ A, V (g i)) < n", TYPE_ERROR)
    reject("TollAcceptance.lean", "∃ w, 2^(a p) ≤ w ∧ Balance",
           "∃ w, 2^(a p) < w ∧ Balance", TYPE_ERROR)
    reject("TollAcceptance.lean", "paid f (u p + billed k",
           "¬ paid f (u p + billed k", TYPE_ERROR)
    reject("TollAcceptance.lean", "paid f (billed k (t+n+limit",
           "¬ paid f (billed k (t+n+limit", TYPE_ERROR)
    reject("EdgeGateAcceptance.lean", "C.card ≤ 2^Z.card",
           "C.card > 2^Z.card", TYPE_ERROR)
    reject("EdgeGateAcceptance.lean", "R ⊆ p.ones ∧ p.active",
           "¬ R ⊆ p.ones ∧ p.active", TYPE_ERROR)
    reject("EdgeGateAcceptance.lean", "2*weight C a (insert i R) ≤",
           "2*weight C a (insert i R) >", TYPE_ERROR)
    reject("EdgeGateAcceptance.lean", "2^(r+n+d (activate touch base T)) ≤",
           "2^(r+n+d (activate touch base T)) >", TYPE_ERROR)
    reject("EdgeGateAcceptance.lean", "biUnion N).card ≤",
           "biUnion N).card >", TYPE_ERROR)
    reject("EdgeGateAcceptance.lean", "k i ≤ ∑ i ∈ P",
           "k i > ∑ i ∈ P", TYPE_ERROR)
    reject("EdgeGateAcceptance.lean", "Q.card + A.card ≤",
           "Q.card + A.card >", TYPE_ERROR)
    reject("EdgeGateAcceptance.lean", "b i) * 2^r ≤ n :=",
           "b i) * 2^r > n :=", TYPE_ERROR)
    reject("EdgeGateAcceptance.lean", "side)*V f ≤ denom",
           "side)*V f > denom", TYPE_ERROR)
    reject("EdgeGateAcceptance.lean", "c z*V f ≤ v*V",
           "c z*V f > v*V", TYPE_ERROR)
    reject("EdgeGateAcceptance.lean", "b i ≤ L.card^4",
           "b i > L.card^4", TYPE_ERROR)
    reject("EdgeGateAcceptance.lean", "2^(e+253) ≤ v^512",
           "¬ 2^(e+253) ≤ v^512", TYPE_ERROR)
    reject("EdgeGateAcceptance.lean", "2^(n+260) ≤ capital",
           "¬ 2^(n+260) ≤ capital", TYPE_ERROR)
    reject("EdgeGateAcceptance.lean", "∑ p ∈ C, 2^(a p)) ≤ capital",
           "∑ p ∈ C, 2^(a p)) > capital", TYPE_ERROR)
    reject("EdgeGateAcceptance.lean", "paidHere f (j+1) :=",
           "¬ paidHere f (j+1) :=", TYPE_ERROR)
    reject("EdgeGateAcceptance.lean", "t).leaves ≤ 2^d ∧",
           "t).leaves > 2^d ∧", TYPE_ERROR)
    reject("EdgeGateAcceptance.lean", "B.powerset.card ≤ 2*V f",
           "B.powerset.card > 2*V f", TYPE_ERROR)
    reject("EdgeGateAcceptance.lean", "k i) ≤ 512*n",
           "k i) > 512*n", TYPE_ERROR)
    reject("SliceAcceptance.lean", "∃ D : Finset (Finset X)",
           "¬ ∃ D : Finset (Finset X)", TYPE_ERROR)
    reject("SliceAcceptance.lean", "x ⊆ Y) ∧",
           "x ⊆ Y) ∨", TYPE_ERROR)
    reject("SliceAcceptance.lean", "¬P ⊆ Y) ∧",
           "¬P ⊆ Y) ∨", TYPE_ERROR)
    reject("SliceAcceptance.lean", "A.card ≤ (8*M)",
           "A.card < (8*M)", TYPE_ERROR)
    reject("SliceAcceptance.lean", "j ≤ t → r j = j",
           "j ≤ t → r j = j+1", TYPE_ERROR)
    reject("SliceAcceptance.lean", "u.coeff ≠ 0",
           "u.coeff = 0", TYPE_ERROR)
    reject("SliceAcceptance.lean", "v = u ∨ v = w",
           "v = u ∧ v = w", TYPE_ERROR)
    reject("SliceAcceptance.lean", "v i) ≤ 16*k*V :=",
           "v i) > 16*k*V :=", TYPE_ERROR)
    reject("SliceAcceptance.lean", "2^(price s) ≤",
           "2^(price s) >", TYPE_ERROR)
    reject("SliceAcceptance.lean", "(∑ s ∈ F, 2^(Q*price s)",
           "¬ (∑ s ∈ F, 2^(Q*price s)", TYPE_ERROR)
    reject("SliceAcceptance.lean", "bill s ≤ 2*D",
           "bill s > 2*D", TYPE_ERROR)
    reject("SliceAcceptance.lean", "bill s) ≤ D*",
           "bill s) < D*", TYPE_ERROR)
    reject("BudgetAcceptance.lean", "t.fresh ∧ t.only",
           "t.fresh ∨ t.only", TYPE_ERROR)
    reject("BudgetAcceptance.lean", "-1) ≤ r.rank ∧",
           "-1) > r.rank ∧", TYPE_ERROR)
    reject("BudgetAcceptance.lean", "∃ t : Direct.Budget.Tree I, t.fresh ∧ t.depth w",
           "¬ ∃ t : Direct.Budget.Tree I, t.fresh ∧ t.depth w", TYPE_ERROR)
    reject("BudgetAcceptance.lean", "volume ≤ 2^b",
           "volume > 2^b", TYPE_ERROR)
    reject("BudgetAcceptance.lean", "t.depth w ≤ b-1",
           "t.depth w < b-1", TYPE_ERROR)
    reject("BudgetAcceptance.lean", "+ T.card ≤ t.weight",
           "+ T.card > t.weight", TYPE_ERROR)
    reject("BudgetAcceptance.lean", "D ⊆ S ∧ g = v",
           "D ⊆ S ∧ g ≠ v", TYPE_ERROR)
    reject("BudgetAcceptance.lean", "D ⊆ S ∧ g = v",
           "D ⊆ S ∨ g = v", TYPE_ERROR)
    reject("BudgetAcceptance.lean", "p (e i) ≤ 7*w i",
           "p (e i) > 7*w i", TYPE_ERROR)
    reject("BudgetAcceptance.lean", "(sets S w b).card ≤ (sets T p",
           "(sets S w b).card < (sets T p", TYPE_ERROR)
    reject("BudgetAcceptance.lean", "* 2^T.card ≤",
           "* 2^T.card >", TYPE_ERROR)
    reject("BudgetAcceptance.lean", "w j = 0",
           "w j ≠ 0", TYPE_ERROR)
    reject("BudgetAcceptance.lean", "i ∈ T, w i) ≤",
           "i ∈ T, w i) >", TYPE_ERROR)
    reject("BudgetAcceptance.lean", "K+3*p ≤ 7*W",
           "K+3*p > 7*W", TYPE_ERROR)
    reject("BudgetAcceptance.lean", "1 + K + t ≤",
           "1 + K + t >", TYPE_ERROR)
    reject("BudgetAcceptance.lean", "*count ≤ (d+1)",
           "*count > (d+1)", TYPE_ERROR)
    reject("BudgetAcceptance.lean", "SymmetricRows (· ∈ D) u v",
           "¬ SymmetricRows (· ∈ D) u v", TYPE_ERROR)
    reject("BudgetAcceptance.lean", "Function.Injective (fun u => real (e (pick u))) :=",
           "¬ Function.Injective (fun u => real (e (pick u))) :=", TYPE_ERROR)
    reject("BudgetAcceptance.lean", "(sets A w b).card ≤",
           "(sets A w b).card >", TYPE_ERROR)
    reject("BudgetAcceptance.lean", "(sets B p (7*b)).card",
           "(sets B p b).card", TYPE_ERROR)
    reject("PilotAcceptance.lean", ".card ≤ (k+1)*k",
           ".card < (k+1)*k", TYPE_ERROR)
    reject("PilotAcceptance.lean", "i ∈ C \\ U :=",
           "i ∈ U \\ C :=", TYPE_ERROR)
    reject("PilotAcceptance.lean", "hole L N (P.erase i)",
           "¬ hole L N (P.erase i)", TYPE_ERROR)
    reject("PilotAcceptance.lean", ": S.card ≤ 1",
           ": S.card = 1", TYPE_ERROR)
    reject("PilotAcceptance.lean", "then j else !b",
           "then j else b", TYPE_ERROR)
    reject("PilotAcceptance.lean", "some q ∧ K q = false",
           "some q ∧ K q = true", TYPE_ERROR)
    reject("PilotAcceptance.lean", "{i,j} ∨ t.earns",
           "{i,j} ∧ t.earns", TYPE_ERROR)
    reject("PilotAcceptance.lean", "r : t.pivot w j",
           "r : t.pivot w i", TYPE_ERROR)
    reject("PilotAcceptance.lean", "    t.earns C K x {i,j} :=",
           "    ¬ t.earns C K x {i,j} :=", TYPE_ERROR)
    reject("PilotAcceptance.lean", "4*Profiles.count g =",
           "3*Profiles.count g =", TYPE_ERROR)
    reject("PilotAcceptance.lean", "c-b < d-a",
           "c-b > d-a", TYPE_ERROR)
    reject("PilotAcceptance.lean", "balanced A g ∧",
           "balanced A g ∨", TYPE_ERROR)
    reject("PilotAcceptance.lean", "g j ≤ t.paid C U",
           "g j < t.paid C U", TYPE_ERROR)
    reject("PilotAcceptance.lean", "A.card*(d+1)",
           "A.card*d", TYPE_ERROR)
    reject("PilotAcceptance.lean", "f i) + b ≤ 18*d",
           "f i) + b ≤ 17*d", TYPE_ERROR)
    reject("PilotAcceptance.lean", "2 ≤ S.card)",
           "1 ≤ S.card)", TYPE_ERROR)
    reject("PilotAcceptance.lean", "first : extra ≤ 18",
           "first : extra ≤ 19", TYPE_ERROR)
    reject("PilotAcceptance.lean", "volume : 2*b ≤ H",
           "volume : b ≤ H", TYPE_ERROR)
    reject("PilotAcceptance.lean", "large : V < 2*P",
           "large : V ≤ 2*P", TYPE_ERROR)
    reject("PilotAcceptance.lean", "k ≤ 162*r",
           "k ≤ 161*r", TYPE_ERROR)
    reject("RelayAcceptance.lean", "t.earns C K x {i,j}",
           "t.earns C K x {j}", TYPE_ERROR)
    reject("RelayAcceptance.lean", "Y.Nonempty ∧",
           "¬ Y.Nonempty ∧", TYPE_ERROR)
    reject("RelayAcceptance.lean", "(upper w D (2^q)).card ≤ r",
           "(upper w D (2^q)).card < r", TYPE_ERROR)
    reject("RelayAcceptance.lean", "a.length = r ∧",
           "a.length = r+1 ∧", TYPE_ERROR)
    reject("RelayAcceptance.lean", "t.run x,t.toll C x",
           "t.run y,t.toll C x", TYPE_ERROR)
    reject("RelayAcceptance.lean", "face J.toList f) J S",
           "face J.toList f) S J", TYPE_ERROR)
    reject("RelayAcceptance.lean", "↔ J = S :=",
           "↔ J ≠ S :=", TYPE_ERROR)
    reject("RelayAcceptance.lean", "(S \\ J).card ≤ 1",
           "(S \\ J).card = 1", TYPE_ERROR)
    reject("RelayAcceptance.lean", "∃ i ∈ S, V ≤ 2^(3*q)",
           "∃ i ∈ S, V < 2^(3*q)", TYPE_ERROR)
    reject("RelayAcceptance.lean", "(∏ j ∈ D, w j) < V",
           "(∏ j ∈ D, w j) ≥ V", TYPE_ERROR)
    reject("RelayAcceptance.lean", "3*q+2 ≤ t.paid",
           "3*q+1 ≤ t.paid", TYPE_ERROR)
    reject("RelayAcceptance.lean", "∩ G).card ≤ t.toll",
           "∩ G).card < t.toll", TYPE_ERROR)
    reject("RelayAcceptance.lean", "≤ 2*D.card",
           "≤ D.card", TYPE_ERROR)
    reject("RelayAcceptance.lean", "(∏ k ∈ A, w k) ≤ 2^(3*q)",
           "(∏ k ∈ A, w k) ≤ 2^(2*q)", TYPE_ERROR)
    reject("RelayAcceptance.lean", "(∏ i ∈ A ∪ D, w i) ≤ 2^(6*q)",
           "(∏ i ∈ A ∪ D, w i) ≤ 2^(5*q)", TYPE_ERROR)
    reject("RelayAcceptance.lean", "q ≤ D.card :=",
           "q < D.card :=", TYPE_ERROR)
    reject("RelayAcceptance.lean", "P^4 ≤ (2*V)^4",
           "P^4 ≤ V^4", TYPE_ERROR)
    reject("RelayAcceptance.lean", "(choice : 2*P ≤ V ∨",
           "(choice : P ≤ V ∨", TYPE_ERROR)
    reject("RelayAcceptance.lean", "(first : extra ≤ L)",
           "(first : extra ≤ L+1)", TYPE_ERROR)
    reject("RelayAcceptance.lean", "L+P = d ∧",
           "L+P < d ∧", TYPE_ERROR)
    reject("RelayAcceptance.lean", "≤ 6*H*d :=",
           "≤ 5*H*d :=", TYPE_ERROR)
    reject("RelayAcceptance.lean", "t ≤ 9*L*d",
           "t ≤ 8*L*d", TYPE_ERROR)
    reject("TwinAcceptance.lean", "l.ll = false ∧",
           "l.ll = true ∧", TYPE_ERROR)
    reject("TwinAcceptance.lean", "(l.hl = false",
           "(l.hl = true", TYPE_ERROR)
    reject("TwinAcceptance.lean", "l.key = u.key",
           "l.key ≠ u.key", TYPE_ERROR)
    reject("TwinAcceptance.lean", "conflict E i ∧",
           "¬ conflict E i ∧", TYPE_ERROR)
    reject("TwinAcceptance.lean", "z a) ∧ S ⊆ t.seen z",
           "z a) ∧ t.seen z ⊆ S", TYPE_ERROR)
    reject("TwinAcceptance.lean", "x ∪ S ⊆ t.seen z",
           "x ∪ S = t.seen z", TYPE_ERROR)
    reject("TwinAcceptance.lean", "t.paid C K x ≤ t.toll C z",
           "t.paid C K x < t.toll C z", TYPE_ERROR)
    reject("TwinAcceptance.lean", "(∑ i ∈ D, w i) ≤ d ∧",
           "(∑ i ∈ D, w i) < d ∧", TYPE_ERROR)
    reject("TwinAcceptance.lean", "w i) ≤ 1+d :=",
           "w i) ≤ d :=", TYPE_ERROR)
    reject("TwinAcceptance.lean", "w i) ≤ V - (∑ i ∈ D, w i) ∧",
           "w i) < V - (∑ i ∈ D, w i) ∧", TYPE_ERROR)
    reject("TwinAcceptance.lean", "insert j J, w i) ≤ 1+V",
           "insert j J, w i) ≤ V", TYPE_ERROR)
    reject("TwinAcceptance.lean", "t.query K x ≠ some g",
           "t.query K x = some g", TYPE_ERROR)
    reject("TwinAcceptance.lean", "(∀ y, t.run y = f y)",
           "(∀ y, t.run y ≠ f y)", TYPE_ERROR)
    reject("TwinAcceptance.lean", "2^k * (mistakes t f).card",
           "2^(k+1) * (mistakes t f).card", TYPE_ERROR)
    reject("TwinAcceptance.lean", "d < A :=",
           "d+1 < A :=", TYPE_ERROR)
    reject("TwinAcceptance.lean", "3*q/8 + (w-x) < V-x-p :=",
           "q + (w-x) < V-x-p :=", TYPE_ERROR)
    reject("TwinAcceptance.lean", "q + z ≤ 4*(V-P)",
           "q + z ≤ 2*(V-P)", TYPE_ERROR)
    reject("TwinAcceptance.lean", "q+z ≤ 3*(V-P)",
           "q+z ≤ 2*(V-P)", TYPE_ERROR)
    reject("TwinAcceptance.lean", "P ≤ V-M/2",
           "P ≤ V-M", TYPE_ERROR)
    reject("CutAcceptance.lean", "2^t.rank ≤ 2*buds t",
           "2^t.rank ≤ buds t", TYPE_ERROR)
    reject("CutAcceptance.lean", "2^l * profile (3*(r+l)) r",
           "2^(l+1) * profile (3*(r+l)) r", TYPE_ERROR)
    reject("CutAcceptance.lean", "fits (S.erase i) (face C i b) f r :=",
           "fits (S.erase i) (face C i b) f (r-1) :=", TYPE_ERROR)
    reject("CutAcceptance.lean", "(face C i b) f (r-1) :=",
           "(face C i b) f (r-2) :=", TYPE_ERROR)
    reject("CutAcceptance.lean", "t.only (· ∈ S) ∧ t.rank ≤ r",
           "t.only (· ∈ S) ∧ t.rank < r", TYPE_ERROR)
    reject("CutAcceptance.lean", "t.depth (fun _ => 1) ≤ d",
           "t.depth (fun _ => 1) < d", TYPE_ERROR)
    reject("CutAcceptance.lean", "(keys (prune d t)).card < profile d r",
           "(keys (prune d t)).card + 1 < profile d r", TYPE_ERROR)
    reject("CutAcceptance.lean", "2 * mass (face C j b) = mass C",
           "3 * mass (face C j b) = mass C", TYPE_ERROR)
    reject("CutAcceptance.lean", "2^d * err f t.read C",
           "2^(d+1) * err f t.read C", TYPE_ERROR)
    reject("CutAcceptance.lean", "changes g D ≤ space I",
           "changes g D < space I", TYPE_ERROR)
    reject("CutAcceptance.lean", "(mixer (univ \\ H) x z)) Set.univ ≤ a",
           "(mixer (univ \\ H) x z)) Set.univ < a", TYPE_ERROR)
    reject("CutAcceptance.lean", "2^d * mass (deep d t)",
           "2^(d+1) * mass (deep d t)", TYPE_ERROR)
    reject("CutAcceptance.lean", "(head w q).card < profile T r",
           "(head w q).card + 1 < profile T r", TYPE_ERROR)
    reject("CutAcceptance.lean", "h.only (· ∈ head w q)",
           "h.only (· ∉ head w q)", TYPE_ERROR)
    reject("CutAcceptance.lean", "h.rank ≤ r ∧",
           "h.rank < r ∧", TYPE_ERROR)
    reject("CutAcceptance.lean", "h.depth (fun _ => 1) ≤ d",
           "h.depth (fun _ => 1) < d", TYPE_ERROR)
    reject("CutAcceptance.lean", "h.read Set.univ ≤ 2 * space I",
           "h.read Set.univ ≤ space I", TYPE_ERROR)
    reject("CutAcceptance.lean", "accurate W t.read k (8*profile T r*q)",
           "accurate W t.read k (9*profile T r*q)", TYPE_ERROR)
    reject("CutAcceptance.lean", "(hd : d = 3*(r+l))",
           "(hd : d = 2*(r+l))", TYPE_ERROR)
    reject("CutAcceptance.lean", "(ht : T = 32*d)",
           "(ht : T = 16*d)", TYPE_ERROR)
    reject("CutAcceptance.lean", "(low : (P ∩ M).card + u < r)",
           "(low : (P ∩ M).card + u ≤ r)", TYPE_ERROR)
    reject("CutAcceptance.lean", "(room : u+2 < d)",
           "(room : u+2 ≤ d)", TYPE_ERROR)
    reject("CutAcceptance.lean", "(strict : 2^(3*r+1) * (3*a) < k * space I)",
           "(strict : 2^(3*r+1) * (3*a) ≤ k * space I)", TYPE_ERROR)
    reject("CutAcceptance.lean", "2^P.card * mass (box P x)",
           "3^P.card * mass (box P x)", TYPE_ERROR)
    reject("CutAcceptance.lean", ": good f q r d S C t",
           ": good f q (r-1) d S C t", TYPE_ERROR)
    reject("CutAcceptance.lean", "(d+P.card) S C :=",
           "(d+P.card-1) S C :=", TYPE_ERROR)
    reject("CutAcceptance.lean", "(margin : 2*e < g)",
           "(margin : e < g)", TYPE_ERROR)
    reject("CutAcceptance.lean", "4^(b-(j+1))) ≤ 4^b",
           "4^(b-(j+1))) ≤ 3^b", TYPE_ERROR)
    reject("BucketAcceptance.lean", "Fintype.card B + 1",
           "Fintype.card B", TYPE_ERROR)
    reject("BucketAcceptance.lean", "2*(2*(profile T R)^2",
           "1*(2*(profile T R)^2", TYPE_ERROR)
    reject("BucketAcceptance.lean", "≤ 2 * mass (box P z)",
           "≤ mass (box P z)", TYPE_ERROR)
    reject("ControlsAcceptance.lean", "F.card = t ∧ Packing f w ∅ F :=",
           "F.card = t+1 ∧ Packing f w ∅ F :=", TYPE_ERROR)
    reject("ControlsAcceptance.lean", "(Many Z w)).card ≤ (changedColumns Z Y).card",
           "(Many Z w)).card < (changedColumns Z Y).card", TYPE_ERROR)
    reject("ControlsAcceptance.lean", "((w+1) * 2^S.card)",
           "(w * 2^S.card)", TYPE_ERROR)
    reject("ControlsAcceptance.lean", "4^t * (repairable",
           "5^t * (repairable", TYPE_ERROR)
    reject("ControlsAcceptance.lean", "2^b * 3^t * Fintype.card",
           "2^b * 2^t * Fintype.card", TYPE_ERROR)
    reject("ControlsAcceptance.lean", "(rows : 2*((w+1)*2^w)",
           "(rows : 1*((w+1)*2^w)", TYPE_ERROR)
    reject("SixAcceptance.lean", "cells = 33/8 ∧",
           "cells = 32/8 ∧", TYPE_ERROR)
    reject("SixAcceptance.lean", "univ) = 67/16 ∧",
           "univ) = 66/16 ∧", TYPE_ERROR)
    reject("SixAcceptance.lean", "Partition L → 33/8 ≤",
           "Partition L → 34/8 ≤", TYPE_ERROR)
    reject("SixAcceptance.lean", "true → 67/16 ≤",
           "true → 68/16 ≤", TYPE_ERROR)
    reject("SixAcceptance.lean", "cost p cells < cost p (t.parts",
           "cost p cells > cost p (t.parts", TYPE_ERROR)
    reject("SixAcceptance.lean", "true → 268 ≤ t.penalty",
           "true → 269 ≤ t.penalty", TYPE_ERROR)
    reject("SixAcceptance.lean", "univ = 268 ∧",
           "univ = 267 ∧", TYPE_ERROR)
    reject("OrderedAcceptance.lean", "∃ x, Test f P A x ∧ f x",
           "∃ x, Test f P A x ∧ ¬ f x", TYPE_ERROR)
    reject("OrderedAcceptance.lean", "card ≤ (highs f).card",
           "card < (highs f).card", TYPE_ERROR)
    reject("OrderedAcceptance.lean", "q ≤ (n+1)*t.size",
           "q ≤ n*t.size", TYPE_ERROR)
    reject("OrderedAcceptance.lean", "(highs f).card ≤ t.size",
           "(highs f).card < t.size", TYPE_ERROR)
    reject("OrderedAcceptance.lean", "≤ R * max 1 t.cherries",
           "< R * max 1 t.cherries", TYPE_ERROR)
    reject("OrderedAcceptance.lean", "    p*z*q=p*u*q :=\n  Direct.Ordered.swap",
           "    p*z*q≠p*u*q :=\n  Direct.Ordered.swap", TYPE_ERROR)
    reject("OrderedAcceptance.lean", "    p*z*q=p*u*q :=\n  Direct.Ordered.middle",
           "    p*z*q≠p*u*q :=\n  Direct.Ordered.middle", TYPE_ERROR)
    reject("OrderedAcceptance.lean", "v*u*v=v ∧ regularAt g v",
           "v*u*v≠v ∧ regularAt g v", TYPE_ERROR)
    reject("OrderedAcceptance.lean", "p*z*q=p*u*q :=\n  Direct.Ordered.between",
           "p*z*q≠p*u*q :=\n  Direct.Ordered.between", TYPE_ERROR)
    reject("AddressAcceptance.lean", "(X ⊆ C ∧ P \\ C ⊆ repaired",
           "(X ⊆ P ∧ P \\ C ⊆ repaired", TYPE_ERROR)
    reject("AddressAcceptance.lean", "(options f free).card ≤ 2",
           "(options f free).card ≤ 1", TYPE_ERROR)
    reject("AddressAcceptance.lean", "∃ j ∈ options f U, j ∈ C",
           "∃ j ∈ options f U, j ∉ C", TYPE_ERROR)
    reject("AddressAcceptance.lean", "∀ Y, t.eval Y ↔ f Y",
           "∀ Y, t.eval Y ↔ ¬ f Y", TYPE_ERROR)
    reject("AddressAcceptance.lean", "2 * (4^k * 2^w)",
           "2 * (3^k * 2^w)", TYPE_ERROR)
    reject("AddressAcceptance.lean", "t.fresh univ ∧ t.depth ≤ k+w",
           "t.fresh univ ∧ t.depth ≤ w", TYPE_ERROR)
    reject("AddressAcceptance.lean", "t.leaves ≤ 2^(k+w)",
           "t.leaves < 2^(k+w)", TYPE_ERROR)
    reject("AddressAcceptance.lean", "learn w k f univ = some t",
           "learn w 0 f univ = some t", TYPE_ERROR)
    reject("AddressAcceptance.lean", "∀ x, t.eval x ↔ f x",
           "∀ x, t.eval x ↔ ¬ f x", TYPE_ERROR)
    reject("GroupsAcceptance.lean", "Fintype.card J = ((r+2)/2)*((r+3)/2)",
           "Fintype.card J = (r+2)*(r+3)", TYPE_ERROR)
    reject("GroupsAcceptance.lean", "¬Product r v ∧",
           "Product r v ∧", TYPE_ERROR)
    reject("GroupsAcceptance.lean", "∀ i b, Product r (pin v i b)",
           "∀ i b, ¬Product r (pin v i b)", TYPE_ERROR)
    reject("GroupsAcceptance.lean", "∃ i ∈ ctrl, i ∉ fixed",
           "∃ i ∈ ctrl, i ∈ fixed", TYPE_ERROR)
    reject("GroupsAcceptance.lean", "c.card ≤ k ∧ ∀ z",
           "c.card < k ∧ ∀ z", TYPE_ERROR)
    reject("GroupsAcceptance.lean", "(search r v k ∅).Nonempty",
           "(search r v 0 ∅).Nonempty", TYPE_ERROR)
    reject("GroupsAcceptance.lean", "∃ i ∈ B, u i = u j",
           "∃ i ∈ B, u i ≠ u j", TYPE_ERROR)
    reject("GroupsAcceptance.lean", "S.card ≤ r :=",
           "S.card < r :=", TYPE_ERROR)
    reject("GroupsAcceptance.lean", "    u a = u i :=",
           "    u a ≠ u i :=", TYPE_ERROR)
    reject("SweepAcceptance.lean", "B.card ≤ 2 * (B ∩ C).card",
           "B.card < 2 * (B ∩ C).card", TYPE_ERROR)
    reject("SweepAcceptance.lean", "X.card = t).card ≤ 4",
           "X.card = t).card ≤ 3", TYPE_ERROR)
    reject("SweepAcceptance.lean", "f (H ∪ (X \\ A))",
           "f (X \\ A)", TYPE_ERROR)
    reject("SweepAcceptance.lean", "moves f P b)).card ≤ L ∨ W <",
           "moves f P b)).card < L ∨ W <", TYPE_ERROR)
    reject("SweepAcceptance.lean", "D ⊆ C ∧ 0 < D.card",
           "D ⊆ C ∧ 1 < D.card", TYPE_ERROR)
    reject("SweepAcceptance.lean", "(B.card+1)/2",
           "B.card/2", TYPE_ERROR)
    reject("SweepAcceptance.lean", "Nonempty (Routes f W b) :=",
           "Nonempty (Routes f W 0) :=", TYPE_ERROR)
    reject("SweepAcceptance.lean", "k ≤ 2 * (∑ i ∈ C, score",
           "k ≤ 1 * (∑ i ∈ C, score", TYPE_ERROR)
    reject("SweepAcceptance.lean", " * (4*k*b) :=",
           " * (3*k*b) :=", TYPE_ERROR)
    reject("SweepAcceptance.lean", "∧ endAt X :=",
           "∧ ¬endAt X :=", TYPE_ERROR)
    reject("PolyAcceptance.lean", "8 * (d : ℝ)^2 * a",
           "7 * (d : ℝ)^2 * a", TYPE_ERROR)
    reject("PolyAcceptance.lean", "m^2 ≤ 12*l",
           "m^2 ≤ 11*l", TYPE_ERROR)
    reject("PolyAcceptance.lean", "q.eval 1 = 1",
           "q.eval 1 = 0", TYPE_ERROR)
    reject("PolyAcceptance.lean", "96 * (d : ℝ)^2 * a / b",
           "95 * (d : ℝ)^2 * a / b", TYPE_ERROR)
    reject("PolyAcceptance.lean", "b ≤ h x - h z",
           "b ≤ h z - h x", TYPE_ERROR)
    reject("PolyAcceptance.lean", "* expense d (Fintype.card J * d) b",
           "* expense d (Fintype.card J * d) (2*b)", TYPE_ERROR)
    reject("PolyAcceptance.lean", "768 * (d : ℝ) *",
           "767 * (d : ℝ) *", TYPE_ERROR)
    reject("PolyAcceptance.lean", "* 4608^d",
           "* 4607^d", TYPE_ERROR)
    reject("PolyAcceptance.lean", "(Fintype.card J : ℝ)^(d+2)",
           "(Fintype.card J : ℝ)^(d+1)", TYPE_ERROR)
    reject("PolyAcceptance.lean", "votes z ≠ votes x",
           "votes z = votes x", TYPE_ERROR)
    reject("RepeatAcceptance.lean", "3 * Fintype.card I + 2 * ∑",
           "2 * Fintype.card I + 2 * ∑", TYPE_ERROR)
    reject("RepeatAcceptance.lean", "S a k ⊆ S a h",
           "S a h ⊆ S a k", TYPE_ERROR)
    reject("RepeatAcceptance.lean", "B.card ≤ 5*D",
           "B.card ≤ 4*D", TYPE_ERROR)
    reject("RepeatAcceptance.lean", "U.card ≤ 2^(2*D)",
           "U.card < 2^(2*D)", TYPE_ERROR)
    reject("RepeatAcceptance.lean", "occurs j v ≤ occurs j t",
           "occurs j v < occurs j t", TYPE_ERROR)
    reject("RepeatAcceptance.lean", "markedSum t.run M blank t D / 2",
           "markedSum t.run M blank t D / 4", TYPE_ERROR)
    reject("RepeatAcceptance.lean", "2^(27*D +",
           "2^(26*D +", TYPE_ERROR)
    reject("RepeatAcceptance.lean", "(Unate.tau D ε))).card",
           "(Unate.tau D ε / 2))).card", TYPE_ERROR)
    reject("RepeatAcceptance.lean", "(1/4 : ℝ)^e.prior",
           "(1/3 : ℝ)^e.prior", TYPE_ERROR)
    reject("RepeatAcceptance.lean", "4 * ((errors f h).card",
           "3 * ((errors f h).card", TYPE_ERROR)
    reject("RepeatAcceptance.lean", "Y.card ≤ spent p",
           "Y.card < spent p", TYPE_ERROR)
    reject("RepeatAcceptance.lean", "spent p ≤ height t",
           "spent p < height t", TYPE_ERROR)
    reject("RepeatAcceptance.lean", "32*q*(∑ v",
           "64*q*(∑ v", TYPE_ERROR)
    reject("RepeatAcceptance.lean", "Poor (groups R (2*D))",
           "Poor (groups R D)", TYPE_ERROR)
    reject("RepeatAcceptance.lean", "m*d*δ :=",
           "m*δ :=", TYPE_ERROR)
    reject("RepeatAcceptance.lean", "2*L/δ",
           "L/δ", TYPE_ERROR)
    reject("RepeatAcceptance.lean", "depth o ≤ n*(k+k)",
           "depth o ≤ n*k", TYPE_ERROR)
    reject("RepeatAcceptance.lean", "Fintype.card (Input B) ≤ ε",
           "Fintype.card (Input B) < ε", TYPE_ERROR)
    reject("RepeatAcceptance.lean", "≤ 3 * (@Finset.filter",
           "≤ 2 * (@Finset.filter", TYPE_ERROR)
    reject("RepeatAcceptance.lean", "h.leaves ≤ s",
           "h.leaves < s", TYPE_ERROR)
    reject("FitAcceptance.lean", "(1 + 2*q)^B.card",
           "(1 + q)^B.card", TYPE_ERROR)
    reject("FitAcceptance.lean", "(1 + 2*q*m)^r",
           "(1 + q*m)^r", TYPE_ERROR)
    reject("FitAcceptance.lean", "(v.leaves:ℚ) / 2^h",
           "(v.leaves:ℚ) / 2^(h+1)", TYPE_ERROR)
    reject("FitAcceptance.lean", "(v.leaves:ℚ)^2 * δ",
           "(v.leaves:ℚ) * δ", TYPE_ERROR)
    reject("FitAcceptance.lean", "(parity T)| ≤ ((n - 1",
           "(parity T)| < ((n - 1", TYPE_ERROR)
    reject("FitAcceptance.lean", "p.β * minority T.run blank + p.α",
           "p.β * minority T.run blank", TYPE_ERROR)
    reject("FitAcceptance.lean", "0 < influence T.run F i",
           "1 < influence T.run F i", TYPE_ERROR)
    reject("FitAcceptance.lean", "Opt.score price blank o ≤",
           "Opt.score price blank o <", TYPE_ERROR)
    reject("FitAcceptance.lean", "(N:ℚ) ≤ (2 * max",
           "(N:ℚ) < (2 * max", TYPE_ERROR)
    reject("FitAcceptance.lean", "(u - 1) / t + 1",
           "(u - 1) / t", TYPE_ERROR)
    reject("FitAcceptance.lean", "o.leaves ≤ s^r",
           "o.leaves ≤ s", TYPE_ERROR)
    reject("FitAcceptance.lean", "r*(L+u+12)",
           "r*(L+u+11)", TYPE_ERROR)
    reject("FitAcceptance.lean", "Fintype.card (Input I) ≤ ε",
           "Fintype.card (Input I) < ε", TYPE_ERROR)
    reject("FitAcceptance.lean", ".leaves) ≤ r * s^r",
           ".leaves) ≤ s^r", TYPE_ERROR)
    reject("FitAcceptance.lean", "bound (Fintype.card I) L u t * s",
           "bound (Fintype.card I) L u t", TYPE_ERROR)
    reject("SectionAcceptance.lean", "t ≤ Nat.log 2 s / (k-1)",
           "t ≤ Nat.log 2 s / k", TYPE_ERROR)
    reject("SectionAcceptance.lean", "p ≤ 2 ^ b * q",
           "p < 2 ^ b * q", TYPE_ERROR)
    reject("SectionAcceptance.lean", "* 2^(b - 1)",
           "* 2^(b - 2)", TYPE_ERROR)
    reject("SectionAcceptance.lean", "f F i) / 2",
           "f F i) / 3", TYPE_ERROR)
    reject("SectionAcceptance.lean", "≤ Price.sampleCap (Fintype.card I)\n        (Price.edgeTolerance",
           "< Price.sampleCap (Fintype.card I)\n        (Price.edgeTolerance", TYPE_ERROR)
    reject("SectionAcceptance.lean", "(1 / 2^(6*(q*b)+1))",
           "(1 / 2^(5*(q*b)+1))", TYPE_ERROR)
    reject("SectionAcceptance.lean", "≤ M * n ∧",
           "< M * n ∧", TYPE_ERROR)
    reject("SectionAcceptance.lean", "≤ M * 2^(q*b)",
           "≤ M * 2^q", TYPE_ERROR)
    reject("SectionAcceptance.lean", "depth out.1 ≤ d",
           "depth out.1 < d", TYPE_ERROR)
    reject("SectionAcceptance.lean", "out.1.leaves ≤ 2^d",
           "out.1.leaves < 2^d", TYPE_ERROR)
    reject("SectionAcceptance.lean", "(Input I) ≤ ε/2",
           "(Input I) ≤ ε/3", TYPE_ERROR)
    reject("SectionAcceptance.lean", "out.2.length ≤ (Fintype.card I + 1)*s",
           "out.2.length ≤ Fintype.card I*s", TYPE_ERROR)
    reject("Replay.lean", ", `Quot.sound]", "]",
           "Unapproved transitive axiom Quot.sound", ("all",))
