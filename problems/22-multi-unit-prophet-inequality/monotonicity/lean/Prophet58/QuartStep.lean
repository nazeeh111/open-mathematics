import Prophet58.QuartBound
import Prophet58.Single

/-! Sharpened finite comparison and a two-sided enclosure on the first
normalized gap. All tables are for the original infima. -/
namespace Prophet58.Quart
noncomputable section
open Threshold
set_option maxRecDepth 2150
set_option maxHeartbeats 1600000

theorem initial (h : certified 0) :
    1/16 < 4*(val 4 4-val 4 5) ∧ 4*(val 4 4-val 4 5) < 1/8 := by
  obtain ⟨l,u⟩ := enclose (by decide : 0 ≤ 114) h
  have a : (low 0:ℝ) + 64*denominatorN 0 < 64*(low 0:ℝ) := by
    exact_mod_cast initial_separation.1
  have b : (31:ℝ)*high 0 < 32*(denominatorN 0:ℝ) := by
    exact_mod_cast initial_separation.2
  have c : (denominatorN 0:ℝ)/low 0 < 63/64 := by
    rw [div_lt_div_iff₀ (Nat.cast_pos.mpr (low_pos (by decide : 0 ≤ 114))) (by norm_num)]
    linarith only [a]
  have d : 31/32 < (denominatorN 0:ℝ)/high 0 := by
    rw [div_lt_div_iff₀ (by norm_num) (high_pos 0)]
    linarith only [b]
  rw [show val 4 4=1 from full_val 3]
  rw [show 0+5=5 by decide] at l u
  constructor <;> linarith only [c,d,l,u]

private theorem reciprocal_aux {a b c d w : ℝ} (ha : 0 < a) (hd : 0 < d) (hw : 0 < w)
    (h : a*d + w*a*c < w*b*d) : 1/w < b/a - c/d := by
  rw [lt_sub_iff_add_lt,div_add_div _ _ hw.ne' hd.ne',div_lt_div_iff₀ (mul_pos hw hd) ha]
  linarith only [h]

theorem reciprocal {m : ℕ} (h : m < 114) :
    1/(16*((m:ℝ)+5)*((m:ℝ)+2)) <
      (denominatorN m:ℝ)/high m - (denominatorN (m+1):ℝ)/low (m+1) := by
  have v := far h
  rw [separated,decide_eq_true_eq] at v
  have h' := (Nat.cast_lt (α := ℝ)).mpr v
  unfold distance at h'
  push_cast at h'
  have p : (0:ℝ) < low (m+1) := Nat.cast_pos.mpr (low_pos h)
  have w : (0:ℝ) < 16*((m:ℝ)+5)*((m:ℝ)+2) :=
    mul_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) (by norm_num)))
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) (by norm_num))
  exact reciprocal_aux (high_pos m) p w h'

theorem comparison {m : ℕ} (hu : m < 114)
    (h : certified m) (h' : certified (m+1)) :
    1/(16*((m:ℝ)+5)*((m:ℝ)+2)) < val 4 (m+5) - val 4 (m+6) := by
  have l := (enclose hu.le h).1
  have r := (enclose hu h').2
  rw [show m+1+5=m+6 by omega] at r
  exact (reciprocal hu).trans_le (sub_le_sub l r)

theorem compare (a : covers 0 114) {T : ℕ} (ht : 4 ≤ T) (hu : T ≤ 118) :
    1/(16*T*(T-3:ℝ)) < val 4 T-val 4 (T+1) := by
  rcases ht.eq_or_lt with rfl|h
  · have v := (initial (a 0 le_rfl (by decide))).1
    norm_num
    linarith only [v]
  obtain ⟨m,hm,rfl⟩ : ∃ m : ℕ, m < 114 ∧ T=m+5 := ⟨T-5,by omega,by omega⟩
  push_cast
  rw [show (m:ℝ)+5-3=m+2 by ring]
  exact comparison hm (a _ (Nat.zero_le _) hm.le) (a _ (Nat.zero_le _) hm)

end
end Prophet58.Quart
