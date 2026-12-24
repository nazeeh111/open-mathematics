import Direct.CrownOffset

/-! Pinning individual variables and passing to a smaller support. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] {f : Fb I} {x : Input I} {i j : I} {a b : Bool}

def atBit (f : Fb I) (i : I) (a : Bool) : Fb I := fun x => f (pin x i a)
def flat (b : Bool) : Fb I := fun _ => b

omit [DecidableEq I] in
theorem live_values (h : live f) (b : Bool) : ∃ a, f a = b := by
  obtain ⟨u,v,d⟩ := h
  by_cases p : f u = b
  · exact ⟨_,p⟩
  exact ⟨v,by cases e : f u <;> cases g : f v <;> cases b <;> simp [e,g] at *⟩

omit [DecidableEq I] in
theorem flat_of_dead (h : ¬live f) : ∃ c, f = flat c := by
  refine ⟨f (fun _ => false),?_⟩
  funext y
  exact by_contra fun p => h ⟨y,(fun _ => false),p⟩

omit [DecidableEq I] in
theorem dead_flat (a : Bool) : ¬live (flat a : Fb I) := by
  rintro ⟨x,y,h⟩
  exact h rfl

theorem pin_twice (x : Input I) (i : I) (a b : Bool) :
    pin (pin x i a) i b = pin x i b := by
  ext j
  by_cases e : j = i <;> simp [pin,e]

theorem pin_self (x : Input I) (i : I) : pin x i (x i) = x := by
  ext j
  by_cases e : j = i <;> simp [pin,e]

theorem bit_twice (f : Fb I) (i : I) (a b : Bool) :
    atBit (atBit f i a) i b = atBit f i a := by
  funext x
  simp only [atBit,pin_twice]

theorem bit_swap (f : Fb I) (a b : Bool) (h : i ≠ j) :
    atBit (atBit f i a) j b = atBit (atBit f j b) i a := by
  funext x
  exact congrArg f (pin_commute x b a (Ne.symm h))

theorem join_uniform (p : atBit f i false = flat b)
    (q : atBit f i true = flat b) : f = flat b := by
  funext x
  have both : ∀ a, atBit f i a = flat b := by
    intro a
    cases a <;> assumption
  simpa only [atBit,pin_self,flat] using congrFun (both (x i)) x

def sees (f : Fb I) (S : Finset I) :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

theorem sees_less {S : Finset I} (h : sees f (insert i S)) (a : Bool) :
    sees (atBit f i a) S := by
  intro x y agree
  apply h
  intro j mem
  by_cases ji : j = i
  · simp [pin,ji]
  exact (by simpa [pin,ji] using agree j ((mem_insert.mp mem).resolve_left ji))

omit [DecidableEq I] in
theorem sees_empty (h : sees f ∅) : ¬live f := by
  rintro ⟨x,y,d⟩
  exact d (h _ _ (by simp))

omit [DecidableEq I] in
theorem sees_univ [Fintype I] (f : Fb I) : sees f univ := by
  intro x y e
  exact congrArg f (funext fun i => e i (mem_univ i))

end Direct.Crown
