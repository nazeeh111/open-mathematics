import Direct.RuleCheap
import Direct.PrimeCharge

/-! Cover one forced exterior coefficient and adjoin up to two
prescribed interior bits. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Flow

set_option maxHeartbeats 1800000

variable {I : Type} [DecidableEq I] {D B P T : Finset I} {f g : Fn I} {o x y : Input I}
  {h k d : ℕ} {q v : ℝ} {u : ℕ → ℝ} {b : Bool} {i j : I}

def Side (I : Type) [DecidableEq I] (d h : ℕ) (q : ℝ) (u : ℕ → ℝ) :=
  ∀ {E : Finset I} {g : Fn I} {k : ℕ} {b : Bool}, Uses E g → Low k g →
    (∃ y, g y ≠ b) → k < d → Serve E 1 h q (u k) (demand g b)

theorem Side.base [Fintype I] (qp : 0 < q) :
    Side I d 1 q (fun k => 2*(k:ℝ)/q) := by
  intro E f k b data low seen _
  by_cases flat : Flat f
  · obtain ⟨y,t⟩ := seen
    apply Serve.zero (by positivity)
    intro P x p
    exact t ((flat y x).trans (p x (fun _ _ => rfl)))
  obtain ⟨B,hB,top⟩ := highest low flat
  apply (elementary top data q).relax _ (fun _ _ r => r.mono)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hB) (by norm_num)) qp.le

theorem Side.next [Fintype I] (prior : Stage I (v+1) h)
    (g : 3 ≤ d) (hh : 1 ≤ h) (vp : 0 ≤ v+1) :
    Side I d (h+1) ((d:ℝ)+v) (fun k => (k:ℝ)/((d:ℝ)-1)) := by
  intro E f k b data low seen small
  have dp : 3 ≤ (d:ℝ) := by exact_mod_cast g
  have le : (k:ℝ) ≤ (d:ℝ)-1 := by
    have t : (k:ℝ)+1 ≤ d := by exact_mod_cast small
    linarith
  rw [show (d:ℝ)+v = (d:ℝ)-1+(v+1) by ring]
  exact signed_rule prior (by linarith) vp hh data low seen le

theorem Side.inside (s : Side I B.card h q u) (qp : 0 < q) (sub : B ⊆ D)
    (data : Uses (D \ B) f) (low : Low k f) (seen : ∃ y, f y ≠ b)
    (small : k < B.card) (t : T ⊆ B) (len : T.card ≤ 2) (y : Input I) :
    Serve D 1 (h+2) q (weightP q T * u k)
      (fun P x => agrees P x T y ∧ forces B P x f b) := by
  have e : D \ B ⊆ D \ T := by
    intro j hj
    obtain ⟨a,l⟩ := mem_sdiff.mp hj
    exact mem_sdiff.mpr ⟨a,fun mem => l (t mem)⟩
  have ext := (s (data.mono e) low seen small).attach qp (t.trans sub) y
  apply (ext.widen (Subset.refl D) (by omega : 1 ≤ T.card+1)
    (by omega : T.card+h ≤ h+2)).relax le_rfl
  rintro P x ⟨a,g⟩
  refine ⟨a,?_⟩
  intro z eq
  apply g
  intro i hi
  obtain ⟨ip,ib⟩ := mem_sdiff.mp hi
  exact eq i (mem_sdiff.mpr ⟨ip,fun it => ib (t it)⟩)

omit [DecidableEq I] in
theorem agree_one : agrees P x {i} o ↔ i ∈ P ∧ x i = o i := by
  refine ⟨fun h => ⟨singleton_subset_iff.mp h.1,h.2 _ (mem_singleton_self _)⟩,?_⟩
  rintro ⟨mem,e⟩
  refine ⟨singleton_subset_iff.mpr mem,?_⟩
  intro j hj
  rw [mem_singleton.mp hj]
  exact e

theorem agree_turn : agrees P x {i} (turn i o) ↔ i ∈ P ∧ x i ≠ o i := by
  rw [agree_one,turn,if_pos rfl]
  exact and_congr_right' ((show ∀ a b : Bool, a = (!b) ↔ a ≠ b by decide) _ _)

theorem agree_two (ne : i ≠ j) :
    agrees P x {i,j} (turn j o) ↔ i ∈ P ∧ x i = o i ∧ j ∈ P ∧ x j ≠ o j := by
  have pair : agrees P x {i,j} (turn j o) ↔
      agrees P x {i} (turn j o) ∧ agrees P x {j} (turn j o) := by
    simp only [agrees,insert_subset_iff,singleton_subset_iff,Agrees,
      forall_mem_insert,mem_singleton,forall_eq]
    tauto
  rw [pair,agree_turn,agree_one,turn,if_neg ne]
  tauto

end Direct.Primes.Flow
