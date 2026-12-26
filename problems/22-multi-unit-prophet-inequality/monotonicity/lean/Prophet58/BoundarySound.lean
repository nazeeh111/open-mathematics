import Prophet58.BoundaryScale
import Prophet58.PolarCalibrated

/-! An integer witness transfers to any larger cutoff. Its initial
rejections are free and require no extra budget for selections. -/
namespace Prophet58.Boundary
noncomputable section
open Polar Gate

variable {m q j b x C : ℕ}

theorem expand {u v p : ℝ} {i : ℕ} (h : Below m p i b u v)
    (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (le : i ≤ j) : Below m p j b u v := by
  induction j,le using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.inherit_left h₀ h₁

theorem sound (hq : q ≤ D) (h : Good (m+2) q j b x C) :
    Below m (prob q) j b (unit x) (unit C) := by
  have hc := ppos q
  have pc := pmax hq
  induction h with
  | zero b => simpa [unit] using Below.zero m 0 b hc pc
  | last => simpa only [unit,Nat.cast_zero,zero_div,div_self Spos.ne']
      using Below.last m 0 (prob q)
  | step p t l r h il ir =>
    obtain ⟨hl,hr,hp,ht,h₀,h₁,hs,ha⟩ := tests hq h
    exact (expand il hc pc hl).step (expand ir hc pc hr) (ppos p) hp pc ht h₀ h₁ hs ha

theorem pay {p : ℝ} (hq : q ≤ D) (hp : prob q ≤ p) (hu : p ≤ 1)
    (h : Good (m+2) q (j+1) b x C) (hb : b ≤ m+2) :
    unit x*b-unit C ≤ sSup (attainable (j+1) m p) := by
  have ub : (b:ℝ) ≤ m+2 := by exact_mod_cast hb
  obtain ⟨v,hv,e⟩ := (sound hq h).bound b (Nat.cast_nonneg _) ub
  have ok := skip_to (n:=m+2) ((ppos q).trans hp) (raise_cutoff hv hp) hb le_rfl
  have att : v ∈ attainable (j+1) m p := by
    simpa only [attainable,Set.mem_setOf_eq,Nat.cast_add,Nat.cast_ofNat] using ok
  exact e.trans (le_csSup (show BddAbove (attainable (j+1) m p) from
    ⟨Gate.value (j+1) (((m:ℝ)+2)-((m+2:ℕ):ℝ)),fun _ w => pay_bound hu w⟩) att)

end
end Prophet58.Boundary
