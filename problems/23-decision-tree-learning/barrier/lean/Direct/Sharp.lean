import Direct.WindowForce

/-!
The finite separation. Input size, unambiguous formula width,
error, exceptional mass and number of parts are explicit integers.
No promise of a small realizing tree is made for this theorem.
-/

open Finset Direct.Slots UniformBarrier Direct.Graphs
open scoped Classical
noncomputable section

namespace Direct.Windows

def Separation (I : Type) [DecidableEq I] [Fintype I] (k w D : ℕ) : Prop :=
  ∃ (f : Input I → Prop) (C : Certificate f w),
    mass f * 2 = Fintype.card (Input I) ∧
    Rare (EasyZero D f) (500*k) ∧
    (∀ (Q : Type) [Fintype Q] (q : Input I → Q) (fixed : Q → Finset I) (a : Q → Bool),
      (∀ i, Graph (part q i) (fixed i)) →
      Rare (wrong f q a) (1152*k) →
      2^(128*k) * Fintype.card (Input I) ≤
        2^(128*k) * (2*mass (large (D := D) q fixed)) + 6 * Fintype.card (Input I) ∧
      2^D ≤ 4 * Fintype.card Q) ∧
    Oracle.Formula w (fun x => decide (f x)) (fun r : records C => r.val.1) (fun r => r.val.2)

theorem separate_at {m k : ℕ} [NeZero (m+m)] (pos : 0 < k) (scale : m = 512*k) :
    Separation (Wire m) k (width m) ((m+m)*k) := by
  have mp : 0 < m := by omega
  obtain ⟨r,short⟩ := Direct.Rankings.short mp
  obtain ⟨G,size,f,⟨C⟩,bal,keep⟩ := construct r pos scale
  refine ⟨f,C,bal,hard_zeros short pos scale size keep,?_,C.form⟩
  intro Q inst q fixed a graph err
  have rare := safe short pos scale size
  have small := force_inside scale keep
  rw [show 1152*k = m+m + 128*k by omega] at err
  exact graph_thickness (Nat.mul_pos (by omega) pos) (by omega : 4 ≤ 128*k)
    bal small rare q fixed a graph err

theorem separation (k : ℕ) (pos : 0 < k) :
    ∃ (I : Type) (_ : DecidableEq I) (_ : Fintype I),
      Fintype.card I = (1024*k)^2 + (1002*(1024*k)+1) ∧
      Separation I k (1002*(1024*k)+1) ((1024*k)*k) := by
  let m := 512*k
  have size : m+m = 1024*k := by unfold m; omega
  haveI : NeZero (m+m) := ⟨by omega⟩
  refine ⟨Wire m,inferInstance,inferInstance,?_,?_⟩
  · simp only [Wire,Pos,Side,Extra,width,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,
      size,pow_two]
  have h := separate_at (m := m) pos rfl
  unfold width at h
  simpa only [size] using h

end Direct.Windows
