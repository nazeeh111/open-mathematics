import Direct.CrownPrune

/-! A missing point in the subcube hull forces at least two units of directional cost. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {f : Fb I} {c : Bool} {k : ℕ}

def attainable (f : Fb I) (c : Bool) : Prop := ∃ x, f x = c

def hole (f : Fb I) (c : Bool) (x : Input I) :=
  f x ≠ c ∧ ∀ i, ∃ y, f y = c ∧ y i = x i

omit [Fintype I] [DecidableEq I] in
theorem from_hole {x : Input I} (yes : attainable f c) (d : hole f c x) : live f := by
  obtain ⟨a,h⟩ := yes
  exact ⟨x,a,fun bad => d.1 (bad.trans h)⟩

omit [Fintype I] in
theorem hit_bit {i : I} {x : Input I} (hy : f x = c) :
    attainable (atBit f i (x i)) c :=
  ⟨x,by simp only [atBit,pin_self,hy]⟩

omit [Fintype I] [DecidableEq I] in
theorem unattainable (no : ¬attainable f c) : f = flat (!c) := by
  funext x
  have bad : f x ≠ c := fun e => no ⟨_,e⟩
  cases t : f x <;> cases c <;> simp [flat,t] at bad ⊢

theorem no_mark (no : ¬attainable f c) : U c f = 0 := by
  rw [unattainable no, U_flat]
  cases c <;> rfl

omit [Fintype I] in
theorem hole_pass {x : Input I} {i : I} (d : hole f c x)
    (only : ∀ y, f y = c → y i = x i) : hole (atBit f i (x i)) c x := by
  refine ⟨by simpa only [atBit,pin_self] using d.1,?_⟩
  intro j
  obtain ⟨y,hy,e⟩ := d.2 j
  refine ⟨y,?_,e⟩
  rw [← only y hy]
  simp only [atBit,pin_self,hy]

theorem hole_cost (t : Mark c f k) (d : ∃ x, hole f c x) (yes : attainable f c) :
    2 ≤ k := by
  induction t with
  | leaf a =>
    obtain ⟨x,h⟩ := d
    exact (dead_flat _ (from_hole yes h)).elim
  | stop g a => have := V_positive a; omega
  | @ask g i l r a b left right =>
    obtain ⟨x,h⟩ := d
    by_cases only : ∀ y, g y = c → y i = x i
    · obtain ⟨y,hy,e⟩ := h.2 i
      have survive := hit_bit (i := i) hy
      rw [e] at survive
      have d' := hole_pass h only
      cases v : x i <;> rw [v] at d' survive
      · have := left ⟨_,d'⟩ survive
        omega
      have := right ⟨_,d'⟩ survive
      omega
    push_neg at only
    obtain ⟨y,hy,e⟩ := only
    obtain ⟨z,hz,u⟩ := h.2 i
    have hz' := hit_bit (i := i) hz
    rw [u] at hz'
    have hy' := hit_bit (i := i) hy
    have both : attainable (atBit g i false) c ∧ attainable (atBit g i true) c := by
      cases vy : y i <;> cases vx : x i <;> simp [vy,vx] at e hy' hz' <;>
        exact ⟨by assumption,by assumption⟩
    obtain ⟨x0,t0⟩ := both.1
    obtain ⟨x1,t1⟩ := both.2
    exact Nat.add_le_add (mark_value a x0 t0) (mark_value b x1 t1)

theorem U_hole (d : ∃ x, hole f c x) (yes : attainable f c) : 2 ≤ U c f :=
  hole_cost (U_realized _ _) d yes

end Direct.Crown
