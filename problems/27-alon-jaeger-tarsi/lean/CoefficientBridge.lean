import GraphTransform
import SplitCertificate

namespace AJT.CoefficientBridge
open TraceShell GraphTransform

/-- The recursive shell factors and the certificate's signed binomial formula
agree throughout the indices used for dimensions at most thirteen. -/
private theorem tableAgreement : ∀ n a i : Fin 14,
    a.val ≤ n.val → i.val ≤ n.val →
    kraw (n.val-a.val) a.val i.val = AJTSplit.krav n.val i.val a.val := by
  native_decide

theorem coefficientAgreement {n a i : Nat} (hn : n ≤ 13) (ha : a ≤ n) (hi : i ≤ n) :
    kraw (n-a) a i = AJTSplit.krav n i a :=
  tableAgreement ⟨n, by omega⟩ ⟨a, by omega⟩ ⟨i, by omega⟩ ha hi

theorem certificateTransform {m : Nat} (cs : List Word) (rect : Rect m cs)
    (hcols : cs.length ≤ 13) (hrows : m ≤ 13)
    {i j : Nat} (hi : i ≤ cs.length) (hj : j ≤ m) :
    rangeSum (cs.length+1) (fun p => rangeSum (m+1) (fun q =>
      (AJTSplit.krav cs.length i p * AJTSplit.krav m j q) * W m cs p q)) =
      (5:Int)^cs.length * V m cs i j := by
  rw [← groupedTransform m cs rect i j]
  apply rangeEq
  intro p hp
  apply rangeEq
  intro q hq
  rw [coefficientAgreement hcols (by omega : p ≤ cs.length) hi,
      coefficientAgreement hrows (by omega : q ≤ m) hj]

#print axioms certificateTransform
end AJT.CoefficientBridge
