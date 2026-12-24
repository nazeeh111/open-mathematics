import Direct.CrownReveal

/-! A literal side forces a constant opposite side. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {f J : Fb I} {Q : Bool → Fb I}
    {b : Bool} {i : I} {S : Finset I}

omit [Fintype I] in
theorem literal_value (h : live f) (d : ∀ a, ¬live (atBit f i a)) (c : Bool) :
    ∃ a, atBit f i a = flat c := by
  obtain ⟨x,hx⟩ := live_values h c
  obtain ⟨e,eq⟩ := flat_of_dead (d (x i))
  have ev : e = c := by
    have s : atBit f i (x i) x = c := by simp only [atBit,pin_self,hx]
    exact (congrFun eq x).symm.trans s
  exact ⟨_,ev ▸ eq⟩

theorem literal_V (d : ∀ a, ¬live (atBit f i a)) : V f ≤ 1 := by
  obtain ⟨b,l⟩ := flat_of_dead (d false)
  obtain ⟨c,r⟩ := flat_of_dead (d true)
  simpa only [l,r,V_flat,Nat.zero_add,Nat.max_eq_left (Nat.zero_le 1)] using V_step f i

theorem V_live_split (p : ∃ a, live (atBit f i a)) :
    V f ≤ V (atBit f i false) + V (atBit f i true) := by
  obtain ⟨a,h⟩ := p
  have x := V_positive h
  have y := V_step f i
  cases a <;> omega

omit [Fintype I] in
theorem strong.alternate {a : Bool} (l : strong Q) (p : atBit (Q b) i a = flat (!b)) :
    Q (!b) = flat (!b) := by
  funext x
  have t := (l b (pin x i a) (congrFun p x)).2 i (x i)
  simpa only [pin_twice,pin_self,flat] using t

theorem solo_side (l : strong Q) (p : live (Q b))
    (d : ∀ a, ¬live (atBit (Q b) i a)) : V (Q false) + V (Q true) ≤ 1 := by
  obtain ⟨a,h⟩ := literal_value p d (!b)
  have u : V (Q (!b)) = 0 := by rw [l.alternate h,V_flat]
  have t := literal_V d
  cases b <;> simp at u t <;> omega

theorem step_side (h : strong Q) (big : 1 < V (Q false)+V (Q true)) (b : Bool) (i : I) :
    V (Q b) ≤ V (atBit (Q b) i false) + V (atBit (Q b) i true) := by
  by_cases d : live (Q b)
  · apply V_live_split
    by_contra no
    push_neg at no
    exact (Nat.not_le.mpr big) (solo_side h d no)
  obtain ⟨c,e⟩ := flat_of_dead d
  rw [e,V_flat]
  omega

end Direct.Crown
