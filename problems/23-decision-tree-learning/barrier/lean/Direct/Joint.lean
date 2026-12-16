import Direct.Reserve
import Direct.ClauseMass

/-! A balanced unambiguous DNF with simultaneous uniform lower bounds
for overlapping CNF clauses and for graphs forming a partition. -/

open Finset Direct.Slots UniformBarrier Direct.Graphs
open scoped Classical
noncomputable section
namespace Direct.Windows

def Joint (I : Type) [DecidableEq I] [Fintype I] (k w D q : ℕ) : Prop :=
  ∃ (f : Input I → Prop) (C : Certificate f w),
    Oracle.Formula w (fun x => decide (f x)) (fun r : records C => r.val.1) (fun r => r.val.2) ∧
    mass f * 2 = Fintype.card (Input I) ∧
    Rare (EasyZero D f) (500*k) ∧
    (∀ (Q : Type) [Fintype Q] (terms : Q → Finset I) (bits : Q → Input I),
      Rare (disagreement f terms bits) q →
      Rare (shortClause D terms bits) 4 ∧
      Fintype.card (Input I) ≤ 4 * mass (longClause D terms bits) ∧
      2^D ≤ 4 * Fintype.card Q) ∧
    (∀ (Q : Type) [Fintype Q] (partId : Input I → Q) (fixed : Q → Finset I) (a : Q → Bool),
      (∀ i, Graph (part partId i) (fixed i)) →
      Rare (wrong f partId a) q →
      2^k * Fintype.card (Input I) ≤
        2^k * (2*mass (large (D := D) partId fixed)) + 6 * Fintype.card (Input I) ∧
      2^D ≤ 4 * Fintype.card Q)

theorem joint_at {m k : ℕ} [NeZero (m+m)] (big : 20 ≤ k) (scale : m = 512*k) :
    Joint (Wire m) k (width m) ((m+m)*k) (m+m) := by
  have pos : 0 < k := by omega
  have mp : 0 < m := by omega
  obtain ⟨r,short⟩ := Direct.Rankings.short mp
  obtain ⟨G,size,f,⟨C⟩,bal,keep⟩ := construct r pos scale
  obtain ⟨force⟩ := spare_row scale keep
  have tiny := safe short pos scale size
  refine ⟨f,C,C.form,bal,hard_zeros short pos scale size keep,?_,?_⟩
  · intro Q inst terms bits err
    have count := row_count scale big
    exact clause_thickness force bal count
      (tiny.weaken (by omega) (fun _ h => h)) terms bits
      (err.weaken (by omega) (fun _ h => h))
  intro Q inst partId fixed a gr err
  exact graph_thickness (Nat.mul_pos (by omega) pos) (by omega : 4 ≤ k)
    bal force.covered (tiny.weaken (by omega) (fun _ h => h)) partId fixed a gr
    (err.weaken (by omega) (fun _ h => h))

theorem joint (k : ℕ) (big : 20 ≤ k) :
    ∃ (I : Type) (_ : DecidableEq I) (_ : Fintype I),
      Fintype.card I = (1024*k)^2 + (1002*(1024*k)+1) ∧
      Joint I k (1002*(1024*k)+1) ((1024*k)*k) (1024*k) := by
  let m := 512*k
  have size : m+m = 1024*k := by unfold m; omega
  haveI : NeZero (m+m) := ⟨by omega⟩
  refine ⟨Wire m,inferInstance,inferInstance,?_,?_⟩
  · simp only [Wire,Pos,Side,Extra,width,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,
      size,pow_two]
  have h := joint_at (m := m) big rfl
  unfold width at h
  simpa only [size] using h

end Direct.Windows
