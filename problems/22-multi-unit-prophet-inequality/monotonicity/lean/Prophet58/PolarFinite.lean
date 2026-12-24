import Prophet58.PolarDual
import Prophet58.PolarScale
import Prophet58.PolarTable

/-! A finite failure of a proposed upper bound for the cutoff relaxation.
The probabilities in this theorem are actions on the deletion tree. -/

namespace Prophet58.Polar
noncomputable section
open Gate Real

namespace Grid

theorem sound {m j b x C : ℕ} (h : Good (m+2) j b x C) :
    Below m cutoff j b (unit x) (unit C) := by
  have hc : 0 ≤ cutoff := by norm_num [cutoff]
  have pc : cutoff ≤ 1 := by norm_num [cutoff]
  induction h with
  | zero j b => simpa [unit] using Below.zero m j b hc pc
  | last j => simpa only [unit,Nat.cast_zero,zero_div,div_self (ne_of_gt scale_pos)]
      using Below.last m j cutoff
  | @step j b u A v B x C t l r h il ir =>
    obtain ⟨ht,_,hl,hx,hs,ha⟩ := tests (m+2) t u A v B x C h
    exact il.step ir hc le_rfl pc ht hl hx hs ha

theorem dominating {m b x C : ℕ} (h : Good (m+2) 6 (b+1) x C)
    (hb : (b+1)+1 = m+2) :
    unit x * ((m:ℝ)+1) - unit C ≤ sSup (Gate.attainable 6 m cutoff) := by
  have hm : b=m := by omega
  subst b
  have a := (sound h).inherit_right (by norm_num [cutoff])
  obtain ⟨z,hz,l⟩ := a.bound ((m:ℝ)+2) (by positivity) le_rfl
  have ub : BddAbove (Gate.attainable 6 m cutoff) :=
    ⟨Gate.value 6 (((m:ℝ)+2)-((m+2:ℕ):ℝ)),
     fun _ t => Gate.pay_bound (by norm_num [cutoff]) t⟩
  exact le_trans (by linarith only [l]) (le_csSup ub (show z ∈ Gate.attainable 6 m cutoff from hz))

end Grid

theorem counter32 :
    14367/100000*Real.sqrt ((1/20:ℝ)*32) < sSup (Gate.attainable 6 30 (1/20)) := by
  have h := Grid.dominating (m := 30) (b := 30) Grid.certificate32 rfl
  norm_num only [Nat.cast_ofNat,show (30:ℝ)+1=31 by norm_num] at h
  exact Grid.strict32.trans_le h

theorem counter34 :
    143724/1000000*Real.sqrt ((1/20:ℝ)*34) < sSup (Gate.attainable 6 32 (1/20)) := by
  have h := Grid.dominating (m := 32) (b := 32) Grid.certificate34 rfl
  norm_num only [Nat.cast_ofNat,show (32:ℝ)+1=33 by norm_num] at h
  exact Grid.strict34.trans_le h

end
end Prophet58.Polar
