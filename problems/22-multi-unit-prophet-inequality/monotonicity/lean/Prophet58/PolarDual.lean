import Prophet58.PolarBound

/-! Equality of the two suprema, tested against the finite
cutoff problem itself. No selection budget is discarded. -/

namespace Prophet58.Polar
noncomputable section
open Set Gate

variable {m j b : ℕ} {cap y z : ℝ}

theorem represented (pc : cap ≤ 1) (h : Pay m cap j b y z) :
    ∃ x C, Line m cap j b x C ∧ z ≤ x*y-C := by
  induction h with
  | empty => exact ⟨0,0,.zero _ _,by simp⟩
  | endtime => exact ⟨1,0,.last _,by simp⟩
  | clip => exact ⟨0,0,.zero _ _,by simp⟩
  | @node j b p w l r hp hc hw hu _ _ ih ir =>
    obtain ⟨u,A,hl,el⟩ := ih
    obtain ⟨v,B,hr,er⟩ := ir
    have hq := hc.trans pc
    have a := mix_mono hp hq el er
    rcases le_total u v with h | h
    · obtain ⟨t,ht,x,hx,hs,e⟩ := tight m hw hu hp hq h A B
      exact ⟨_,_,.step hl hr hp hc ht hx hs,a.trans_eq e⟩
    · have d := a.trans (opposite m hw hu hp hq h A B)
      rcases le_max_iff.mp d with d | d
      · exact ⟨_,_,.keep hl,d⟩
      · exact ⟨_,_,.reject hr,d⟩

def values (m : ℕ) (cap : ℝ) (j b : ℕ) (y : ℝ) :=
  {z | ∃ x C, Line m cap j b x C ∧ z = x*y-C}

theorem comparison (m j b : ℕ) (hc : 0 ≤ cap) (pc : cap ≤ 1)
    (hy : 0 ≤ y) (hu : y ≤ (m:ℝ)+2) :
    sSup {z | Pay m cap j b y z} = sSup (values m cap j b y) := by
  let R := {z | Pay m cap j b y z}
  let S := values m cap j b y
  have upper : BddAbove R :=
    ⟨Gate.value j (y-b),fun _ h => pay_bound pc h⟩
  have reach : ∀ z ∈ S, ∃ v ∈ R, z ≤ v := by
    rintro _ ⟨x,C,h,rfl⟩
    exact (h.minorant hc pc).bound _ hy hu
  have bounded : BddAbove S := by
    refine ⟨Gate.value j (y-b),?_⟩
    intro z hz
    obtain ⟨v,hv,e⟩ := reach z hz
    exact e.trans (pay_bound pc hv)
  apply le_antisymm
  · refine csSup_le (pay_exists m j b hc hu) ?_
    intro z hz
    obtain ⟨x,C,h,e⟩ := represented pc hz
    exact e.trans (le_csSup bounded ⟨_,_,h,rfl⟩)
  · refine csSup_le ⟨_,0,0,.zero _ _,rfl⟩ ?_
    intro z hz
    obtain ⟨v,hv,e⟩ := reach z hz
    exact e.trans (le_csSup upper hv)

theorem initial (m j : ℕ) (hc : 0 ≤ cap) (pc : cap ≤ 1) :
    sSup (attainable j m cap) = sSup (values m cap j (m+2) (m+2:ℝ)) :=
  comparison m j (m+2) hc pc (by positivity) le_rfl

end
end Prophet58.Polar
