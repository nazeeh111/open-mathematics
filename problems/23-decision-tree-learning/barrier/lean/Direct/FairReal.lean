import Direct.FairThreshold
import Mathlib.Data.Real.Archimedean

/-!
State the same threshold for an arbitrary real tolerance in (0,1/2).
Keep the meaning of a positive asymptotic margin explicit, so the
budget sequence need not have a limit.
-/

open UniformBarrier Finset
noncomputable section
namespace Direct.FairGrid
namespace RealError

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 8000

def Margin (q : ℕ → ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ H : ℕ, ∀ h ≥ H,
    (q h : ℝ) ≤ (1/2-δ) * ((h*h:ℕ) : ℝ)

def Power (q : ℕ → ℕ) (ε : ℝ) (cap : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∃ a H : ℕ, ∀ h ≥ H, ∀ s : ℕ, ∀ (I : Type) [DecidableEq I] [Fintype I],
    ∀ f : Grid h → Input I → Bool, answers (q h) f → Good f s →
    ∀ G, ∃ T : UniformBarrier.Tree I, T.leaves ≤ cap a s (Fintype.card I) (h*h) ∧
      ((univ.filter fun x => T.run x ≠ f G x).card : ℝ) ≤
        ε * (Fintype.card (Input I) : ℝ)

theorem margin (q : ℕ → ℕ) : Below q ↔ Margin q := by
  constructor
  · rintro ⟨m,H,p,z⟩
    have mpos : (0:ℝ) < 4*m := mul_pos (by norm_num) (by exact_mod_cast p)
    refine ⟨1/(4*m),one_div_pos.mpr mpos,H,?_⟩
    intro h high
    have y : 4*(m:ℝ)*q h + (h:ℝ)*h ≤ 2*m*(h*h) := by exact_mod_cast z h high
    have w := mul_div_cancel₀ (1:ℝ) mpos.ne'
    push_cast
    apply le_of_mul_le_mul_left _ mpos
    have e := congrArg (fun x : ℝ => x*h*h) w
    linarith only [y,e]
  rintro ⟨δ,p,H,z⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(4*δ))
  have fp : (0:ℝ) < 4*δ := mul_pos (by norm_num) p
  have mpos : (0:ℝ) < m := lt_trans (one_div_pos.mpr fp) hm
  have small := (div_lt_iff₀ fp).mp hm
  refine ⟨m,H,by exact_mod_cast mpos,?_⟩
  intro h high
  have y := mul_le_mul_of_nonneg_left (z h high) mpos.le
  have e := mul_le_mul_of_nonneg_right small.le (Nat.cast_nonneg (α := ℝ) (h*h))
  push_cast at y e
  have r : 4*(m:ℝ)*q h + (h:ℝ)*h ≤ 2*m*(h*h) := by linarith only [y,e]
  exact_mod_cast r

theorem upper {q : ℕ → ℕ} {ε : ℝ} (positive : 0 < ε) (below : Below q) :
    Power q ε (fun a s _ _ => s^a) := by
  obtain ⟨t,ht⟩ := exists_nat_gt (1/ε)
  let d := t+3
  have bound : (1:ℝ) < d*ε := (div_lt_iff₀ positive).mp
    (ht.trans_le (by exact_mod_cast (show t ≤ d by unfold d; omega)))
  obtain ⟨a,H,g⟩ := forward (d := d) (p := 1) (by decide) below
  refine ⟨a,H,?_⟩
  intro h pos s I D F f p yes G
  obtain ⟨T,size,err⟩ := g h pos s I f p yes G
  refine ⟨T,size,?_⟩
  rw [one_mul] at err
  let e := (univ.filter fun x => T.run x ≠ f G x).card
  have y : (d:ℝ)*e ≤ Fintype.card (Input I) := by exact_mod_cast err
  have b := mul_le_mul_of_nonneg_right bound.le
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Input I)))
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by unfold d; omega)
  apply le_of_mul_le_mul_left _ dp
  change (d:ℝ)*e ≤ _
  linarith only [b,y]

theorem joint_power {q : ℕ → ℕ} {ε : ℝ}
    (p : Power q ε (fun a s _ _ => s^a)) :
    Power q ε (fun a s n N => (max s (max n N))^a) := by
  obtain ⟨a,H,g⟩ := p
  refine ⟨a,H,?_⟩
  intro h pos s I D F f p yes G
  obtain ⟨T,size,err⟩ := g h pos s I f p yes G
  exact ⟨T,size.trans (Nat.pow_le_pow_left (le_max_left _ _) _),err⟩

theorem lower {q : ℕ → ℕ} {ε : ℝ} (small : ε < 1/2)
    (p : Power q ε (fun a s n N => (max s (max n N))^a)) :
    Below q := by
  have pp : 0 < 1-2*ε := by linarith
  obtain ⟨t,ht⟩ := exists_nat_gt (ε/(1-2*ε))
  have e := (div_lt_iff₀ pp).mp ht
  have y : ((2*t+1 : ℕ) : ℝ) * ε ≤ t := by push_cast; linarith
  apply reverse (p := t) (d := 2*t+1) (by omega)
  obtain ⟨a,H,g⟩ := p
  refine ⟨a,H,?_⟩
  intro h pos s I D F f budget yes G
  obtain ⟨T,size,err⟩ := g h pos s I f budget yes G
  refine ⟨T,size,?_⟩
  have z := mul_le_mul_of_nonneg_left err (Nat.cast_nonneg (α := ℝ) (2*t+1))
  rw [← mul_assoc] at z
  have w := z.trans (mul_le_mul_of_nonneg_right y (Nat.cast_nonneg _))
  exact_mod_cast w

theorem classification (q : ℕ → ℕ) (ε : ℝ) (p : 0 < ε) (u : ε < 1/2) :
    (Margin q ↔ Power q ε (fun a s _ _ => s^a)) ∧
    (Margin q ↔ Power q ε (fun a s n N => (max s (max n N))^a)) := by
  rw [← margin q]
  exact ⟨⟨upper p,fun h => lower u (joint_power h)⟩,
         ⟨fun h => joint_power (upper p h),lower u⟩⟩

end RealError
end Direct.FairGrid
