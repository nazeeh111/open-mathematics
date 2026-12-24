import Direct.CrownPort

/-! A live side function exposes the tested block. Both side functions themselves occur as restrictions. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {f J : Fb I} {Q : Bool → Fb I}
    {b : Bool} {i : I} {S : Finset I}

theorem Split.V_answer (h : Split S J Q f) (a : live J) (b : Bool) :
    V (Q b) ≤ V f := by
  obtain ⟨y,hy⟩ := live_values a b
  exact h.recover hy ▸ V_slice (univ \ S) y f

theorem Split.U_answer (h : Split S J Q f) (a : live J) (b c : Bool) :
    U c (Q b) ≤ U c f := by
  obtain ⟨y,hy⟩ := live_values a b
  exact h.recover hy ▸ U_slice c (univ \ S) y f

theorem Split.live_answer (h : Split S J Q f) (a : live J) (p : live (Q b)) :
    live f := by
  by_contra dead
  obtain ⟨c,rfl⟩ := flat_of_dead dead
  have q := h.V_answer a b
  rw [V_flat] at q
  have := V_positive p
  omega

theorem edge_exists (h : live f) : ∃ x i c, f (pin x i c) ≠ f x := by
  by_contra no
  push_neg at no
  have same : ∀ (S : Finset I) (x y : Input I), f (splice S y x) = f x := by
    intro W x y
    induction W using Finset.induction_on with
    | empty =>
      have eq : splice ∅ y x = x := by ext j; simp [splice]
      rw [eq]
    | @insert k W _ ih =>
      have eq : splice (insert k W) y x = pin (splice W y x) k (y k) := by
        ext j
        by_cases ne : j = k <;> simp [ne,splice,pin]
      rw [eq,no,ih]
  obtain ⟨x,y,d⟩ := h
  have p : splice univ x y = x := by ext j; simp [splice]
  exact d (p ▸ same univ y x)

theorem strong.pivotal (h : strong Q) (p : live (Q b)) :
    ∃ z, ∀ c, Q c z = c := by
  obtain ⟨x,i,a,d⟩ := edge_exists p
  suffices ∃ z, Q b z = b ∧ Q (!b) z = !b by
    obtain ⟨v,m,n⟩ := this
    exact ⟨v, by intro c; cases b <;> cases c <;> first | exact m | exact n⟩
  by_cases e : Q b x = b
  · have r : Q b (pin x i a) = !b := by
      cases f : Q b (pin x i a) <;> cases b <;> simp [e,f] at *
    have w := (h b _ r).2 i (x i)
    exact ⟨x,e,by simpa only [pin_twice,pin_self] using w⟩
  have r : Q b x = !b := by
    cases q : Q b x <;> cases b <;> simp [q] at *
  exact ⟨pin x i a, by cases t : Q b (pin x i a) <;> cases b <;>
    simp [t,r] at *, (h b _ r).2 i a⟩

theorem Split.expose (h : Split S J Q f) (p : live (Q b)) : ∃ z, slice f S z = J := by
  obtain ⟨z,hz⟩ := h.first.pivotal p
  refine ⟨z,?_⟩
  funext x
  have e : J (splice S x z) = J x := h.inner _ _ (by intro i hi; simp [splice,hi])
  rw [slice,h.run,e]
  refine (h.side (J x) _ z ?_).trans (hz (J x))
  intro i hi
  simp [splice,(mem_sdiff.mp hi).2]

end Direct.Crown
