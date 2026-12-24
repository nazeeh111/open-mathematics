import Direct.CrownMask

/-! Each failed single move to a constant has the color of the incoming value. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] {S M : Finset I} {f : Fb I}
  {x y : Input I} {k j : I}

def pin (x : Input I) (k : I) (b : Bool) : Input I :=
  fun j => if j = k then b else x j

def constOn (f : Fb I) (S : Finset I) (x : Input I) (b : Bool) :=
  ∀ a, slice f S x a = b

def increasing (f : Fb I) := ∀ a b, (∀ i, a i = true → b i = true) →
    f a = true → f b = true

theorem value_fixed {c : Bool} (h : constOn f S x c) : ¬ live (slice f S x) := by
  rintro ⟨a,b,bad⟩
  exact bad ((h a).trans (h b).symm)

theorem terms_common (h : ¬ live (slice f S x)) (a b : Input I) :
    slice f S x a = slice f S x b :=
  by_contra fun ne => h ⟨a,b,ne⟩

theorem endpoints (h : live (slice f S x)) : ∀ b : Bool, ∃ a, slice f S x a = b := by
  obtain ⟨a,c,d⟩ := h
  intro b
  by_cases e : slice f S x a = b
  · exact ⟨_,e⟩
  exact ⟨c,by cases p : slice f S x a <;> cases q : slice f S x c <;>
      cases b <;> simp [p,q] at *⟩

theorem moved_color (h : increasing f) (act : live (slice f S x)) {b : Bool}
    (stuck : ¬ live (slice f S (pin x k b))) : constOn f S (pin x k b) b := by
  obtain ⟨a,ea⟩ := endpoints act b
  intro w
  rw [terms_common stuck w a]
  cases b
  · cases e : slice f S (pin x k false) a
    · rfl
    have bad := h (splice S a (pin x k false)) (splice S a x) (by
      intro i
      by_cases p : i ∈ S <;> simp only [splice,p,if_true,if_false] <;> by_cases q : i = k <;> simp [pin,q]) e
    exact (Bool.false_ne_true (ea.symm.trans bad)).elim
  exact h (splice S a x) (splice S a (pin x k true)) (by
    intro i
    by_cases p : i ∈ S <;> simp only [splice,p,if_true,if_false] <;> by_cases q : i = k <;> simp [pin,q]) ea

theorem moved_forced {u : Input I} {b : Bool} (a : live (slice f S x))
    (c : live (slice f S (pin x k b)))
    (bad : slice f S x u ≠ slice f S (pin x k b) u) : needed f S k :=
  edge_forced a c bad (by intro i hi; simp [pin,hi])

end Direct.Crown
