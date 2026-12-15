import Prophet58.TrioBound
import Prophet58.TrioSmall
import Prophet58.StripTail
import Prophet58.Single

/-! Sharpened finite comparison and a two-sided enclosure on the first
normalized gap. All tables are for the original infima. -/
namespace Prophet58.Trio
noncomputable section
open Threshold

theorem initial (h : certified 0) :
    1/8 < 3*(val 3 3-val 3 4) ∧ 3*(val 3 3-val 3 4) < 127/1000 := by
  obtain ⟨l,u⟩ := enclose (by decide : 0 ≤ 211) h (small 0)
  have a : (low 0:ℝ) + 24*denominatorN 0 < 24*(low 0:ℝ) := by
    exact_mod_cast initial_separation.1
  have b : (2873:ℝ)*high 0 < 3000*(denominatorN 0:ℝ) := by
    exact_mod_cast initial_separation.2
  have c : (denominatorN 0:ℝ)/low 0 < 23/24 := by
    rw [div_lt_div_iff₀ (Nat.cast_pos.mpr (low_pos (by decide : 0 ≤ 211))) (by norm_num)]
    linarith only [a]
  have d : 2873/3000 < (denominatorN 0:ℝ)/high 0 := by
    rw [div_lt_div_iff₀ (by norm_num) (high_pos 0)]
    linarith only [b]
  rw [show val 3 3=1 from full_val 2]
  rw [show 0+4=4 by decide] at l u
  constructor <;> linarith only [c,d,l,u]

theorem reciprocal {m : ℕ} (h : m < 211) :
    1/(8*((m:ℝ)+4)*((m:ℝ)+2)) <
      (denominatorN m:ℝ)/high m - (denominatorN (m+1):ℝ)/low (m+1) := by
  have v := far h
  rw [separated,decide_eq_true_eq] at v
  have h' := (Nat.cast_lt (α := ℝ)).mpr v
  unfold distance at h'
  push_cast at h'
  have p : (0:ℝ) < low (m+1) := Nat.cast_pos.mpr (low_pos h)
  have q := high_pos m
  have w : (0:ℝ) < 8*((m:ℝ)+4)*((m:ℝ)+2) := by positivity
  rw [lt_sub_iff_add_lt,div_add_div _ _ w.ne' p.ne',div_lt_div_iff₀ (mul_pos w p) q]
  linarith only [h']

theorem comparison {m : ℕ} (hu : m < 211)
    (h : certified m) (h' : certified (m+1)) :
    1/(8*((m:ℝ)+4)*((m:ℝ)+2)) < val 3 (m+4) - val 3 (m+5) := by
  have l := (enclose hu.le h (small m)).1
  have r := (enclose hu h' (small (m+1))).2
  rw [show m+1+4=m+5 by omega] at r
  exact (reciprocal hu).trans_le (sub_le_sub l r)

theorem compare (a : covers 0 211) {T : ℕ} (ht : 3 ≤ T) (hu : T ≤ 214) :
    1/(8*T*(T-2:ℝ)) < val 3 T-val 3 (T+1) := by
  rcases ht.eq_or_lt with rfl|h
  · have v := (initial (a 0 le_rfl (by decide))).1
    norm_num
    linarith only [v]
  obtain ⟨m,hm,rfl⟩ : ∃ m : ℕ, m < 211 ∧ T=m+4 := ⟨T-4,by omega,by omega⟩
  push_cast
  rw [show (m:ℝ)+4-2=m+2 by ring]
  exact comparison hm (a _ (Nat.zero_le _) hm.le) (a _ (Nat.zero_le _) hm)

theorem weaker {T : ℕ} (h : 3 ≤ T) : Strip.lowerGap T < 1/(8*T*(T-2:ℝ)) := by
  have ht : (3:ℝ) ≤ T := by exact_mod_cast h
  have p : 0 < (T:ℝ)-2 := by linarith
  rw [Strip.lowerGap,div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [ht]

end
end Prophet58.Trio
