import Kernel
import Common

/-! Affine multipliers of separate sign rows and the lag condition they force. -/
namespace Legendre

open Finset

theorem affine_lags {x : UnitIndex → ℤ} {u : UnitIndex} (unit : IsUnit u)
    (h : Multiplier x u) : Fixed (corr x) u := by
  obtain ⟨d, f⟩ := h
  let σ := (Units.mulLeft unit.unit).trans (Equiv.addRight d)
  have hσ (i) : σ i = u*i+d := by
    change (unit.unit : UnitIndex)*i+d = _
    rw [unit.unit_spec]
  intro s
  calc
    corr x (u*s) = ∑ i, x (σ i)*x (σ i+u*s) :=
      (Equiv.sum_comp σ (fun j => x j*x (j+u*s))).symm
    _ = corr x s := by
      apply sum_congr rfl
      intro i _
      rw [hσ, add_right_comm, ← mul_add, f i, f (i+s)]

theorem jointly_fixed_lags {a b : UnitIndex → ℤ} (h : IsPair a b)
    {u : UnitIndex} (hu : IsUnit u) (p : Multiplier a u ∨ Multiplier b u) :
    Common (corr a) (corr b) u := by
  have e (s : UnitIndex) : corr a (u*s) + corr b (u*s) = corr a s + corr b s := by
    rw [pair_corr h, pair_corr h]
    have iz : u*s = 0 ↔ s=0 :=
      ⟨fun f => (Units.mulLeft hu.unit).injective (by
        change (hu.unit : UnitIndex)*s = (hu.unit : UnitIndex)*0
        rw [hu.unit_spec, f, mul_zero]),
       fun f => by rw [f,mul_zero]⟩
    simp only [iz]
  rcases p with p|p
  · have fa := affine_lags hu p
    exact ⟨fa, fun i => add_left_cancel (by simpa only [fa i] using e i :
       corr a i + corr b (u*i) = corr a i + corr b i)⟩
  · have fb := affine_lags hu p
    exact ⟨fun i => add_right_cancel (by simpa only [fb i] using e i :
       corr a (u*i) + corr b i = corr a i + corr b i), fb⟩

theorem column_three (w : UnitIndex → ℤ) (s : UnitIndex) :
    project p111 w (p111 s) = w s + w (s+111) + w (s+222) := by
  have ab : s ≠ s + 111 := by simpa [ne_comm] using (show (0:UnitIndex) ≠ 111 by decide)
  have ac : s ≠ s + 222 := by simpa [ne_comm] using (show (0:UnitIndex) ≠ 222 by decide)
  have bc : s+111 ≠ s + 222 := by simpa using (show (111:UnitIndex) ≠ 222 by decide)
  have eq : ({s,s+111,s+222} : Finset UnitIndex) =
      univ.filter (fun i => p111 i = p111 s) := by
    apply eq_of_subset_of_card_le
    · intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl|rfl|rfl <;>
        simp [map_add, show p111 111 = 0 by decide, show p111 222 = 0 by decide]
    · rw [fibers p111 onto111 3 (by simp [ZMod.card])]
      simp [ab,ac,bc]
  unfold project
  rw [← sum_filter, ← eq]
  simp [ab,ac,bc,add_assoc]

theorem fixed_lag_fiber {a : UnitIndex → ℤ} (h : Fixed (corr a) 112)
    (s : UnitIndex) (hs : p3 s ≠ 0) :
    corr (project p111 a) (p111 s) = 3*corr a s := by
  have q (t : UnitIndex) (ht : p3 t ≠ 0) : corr a (t+111)=corr a t := by
    exact (step112 t ht).elim (fun e => e ▸ h t)
      (fun e => e ▸ (h (112*t)).trans (h t))
  have r := q (s+111) (by rw [map_add,show p3 111 = 0 by decide,add_zero]; exact hs)
  rw [add_assoc,show (111:UnitIndex)+111=222 by decide] at r
  rw [project_corr,column_three,r,q s hs]
  ring

def thirdGraph (u : UnitIndex) : Prop := u = 10 ∨ u = 121 ∨ u = 232

/-- Pick the generators with residue 10 modulo 37. No centering assumption
on either row is needed. -/
theorem distinct_lag_test {a b : UnitIndex → ℤ} (h : IsPair a b)
    {u v : UnitIndex} (hu : thirdGraph u) (hv : thirdGraph v) (ne : u ≠ v)
    (uu : IsUnit u) (uv : IsUnit v) (ha : Multiplier a u) (hb : Multiplier b v) :
    Common (corr a) (corr b) 112 ∧
    ∀ s : UnitIndex, p3 s ≠ 0 →
      corr (project p111 a) (p111 s) = 3*corr a s ∧
      corr (project p111 b) (p111 s) = 3*corr b s := by
  have z : u*v^2 = 112 ∨ (u*v^2)^2 = 112 := by
    rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | decide
  have f := (jointly_fixed_lags h uu (Or.inl ha)).mul
    ((jointly_fixed_lags h uv (Or.inr hb)).pow 2)
  have q : Common (corr a) (corr b) 112 := by
    rcases z with e|e
    · exact e ▸ f
    · exact e ▸ f.pow 2
  exact ⟨q,fun s hs => ⟨fixed_lag_fiber q.1 s hs, fixed_lag_fiber q.2 s hs⟩⟩

end Legendre
