import Prophet58.PolarComplete
import Prophet58.Polar158
import Prophet58.PolarSeparator
import Prophet58.BandStep

/-! The two-slot relaxation at the true separator for N = 160.
The cutoff test fails with both integer budgets retained.
The two original infima still decrease strictly. -/
namespace Prophet58.Polar
noncomputable section
open Gate

theorem raise_cutoff {m j b : ℕ} {p q y z : ℝ} (h : Pay m p j b y z) (hp : p ≤ q) :
    Pay m q j b y z := by
  induction h with
  | empty i t => exact .empty i t
  | endtime i t => exact .endtime i t
  | clip i l h₁ h₂ e => exact .clip i l h₁ (h₂.trans hp) e
  | node h₁ h₂ a b _ _ il ir => exact .node h₁ (h₂.trans hp) a b il ir

theorem skip_to {m j b n : ℕ} {p z : ℝ} (hp : 0 ≤ p)
    (h : Pay m p (j+1) b b z) (l : b ≤ n) (u : n ≤ m+2) :
    Pay m p (j+1) n n z := by
  induction n,l using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    have a : ((n+1:ℕ):ℝ) ≤ (m:ℝ)+2 := by exact_mod_cast u
    exact shift hp a (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n])
      (by simpa only [Nat.cast_succ,add_sub_cancel_right] using ih (by omega))

theorem price160 {p : ℝ} (hp : 1/20 ≤ p) (hu : p ≤ 1) :
    351573635887/1000000000000 ≤ sSup (attainable 2 156 p) := by
  have line := Grid.sound (m:=156) Grid.certificate158
  obtain ⟨v,realized,hv⟩ := line.bound 32 (by norm_num) (by norm_num)
  have a : Pay 156 p (1+1) 32 (↑(32:ℕ)) v := by
    simpa only [Nat.cast_ofNat] using raise_cutoff realized hp
  have v0 := skip_to (n:=156+2) (by linarith only [hp]) a (by decide) le_rfl
  have v1 : v ∈ attainable 2 156 p := by
    simpa only [attainable,Set.mem_setOf_eq,Nat.cast_add,Nat.cast_ofNat] using v0
  have ub : BddAbove (attainable 2 156 p) :=
    ⟨Gate.value 2 (((156:ℝ)+2)-((156+2:ℕ):ℝ)),fun _ w => pay_bound hu w⟩
  apply le_trans _ (le_csSup ub v1)
  norm_num [Grid.unit,Grid.scale] at hv ⊢
  linarith only [hv]

theorem separate160 :
    1/(200*(160:ℝ)^2) ≤ IID.ratioInf 2 159 - IID.ratioInf 2 160 := by
  rw [IID.original (by decide : 2 ≤ 159),IID.original (by decide : 2 ≤ 160)]
  have h := Band.comparison (m:=156) (by decide) (by decide)
    (Band.checked06 156 le_rfl (by decide)) (Band.checked06 157 (by decide) (by decide))
  rw [Nat.cast_ofNat,show (156:ℝ)+4=160 by norm_num] at h
  exact h

theorem actual160 :
    Nonempty (Calibration 1 156) ∧ 419/500 < IID.ratioInf 2 160 ∧
    (∀ C : Calibration 1 156, 1/20 < C.p ∧
      2*(1-IID.ratioInf 2 160) + 27/1000 < sSup (attainable 2 156 C.p)) ∧
    1/(200*(160:ℝ)^2) ≤ IID.ratioInf 2 159 - IID.ratioInf 2 160 := by
  have e := IID.original (by decide : 2 ≤ 160)
  refine ⟨calibration 1 156,by rw [e];exact lower160,?_,separate160⟩
  intro C
  have h := separator160 C
  refine ⟨h,?_⟩
  rw [e]
  linarith only [price160 h.le C.support.2.le,lower160]

end
end Prophet58.Polar
