import Direct.TollPrivate

/-! Width measured in colors of raw variables drops at a terminal block. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.GraphGate
set_option maxHeartbeats 360000

variable {I J : Type} [DecidableEq I] [DecidableEq J]
    {f : Fb I} {k : ℕ} {tag : I → J} {i : I} {b : Bool}

/-- Each positive word has a certificate on at most k blocks. -/
def thin (tag : I → J) (f : Fb I) (k : ℕ) :=
  ∀ x, f x = true → ∃ S : Finset J, S.card ≤ k ∧
    ∀ y, (∀ i, tag i ∈ S → x i = y i) → f y = true

/-- The residual has become independent of every bit in the specified block. -/
def gone (tag : I → J) (f : Fb I) (j : J) :=
  ∀ x y, (∀ i, tag i ≠ j → x i = y i) → f x = f y

omit [DecidableEq I] [DecidableEq J] in
theorem thin.positive (d : thin tag f k) (p : live f) : 1 ≤ k := by
  obtain ⟨x,hx⟩ := live_values p true
  obtain ⟨y,hy⟩ := live_values p false
  obtain ⟨S,n,c⟩ := d x hx
  by_contra bad
  have e : S = ∅ := card_eq_zero.mp (by omega)
  exact Bool.false_ne_true (hy.symm.trans (c y (by simp [e])))

omit [DecidableEq J] in
theorem thin.pin (d : thin tag f k) (i : I) (b : Bool) : thin tag (atBit f i b) k := by
  intro x hx
  obtain ⟨S,n,c⟩ := d (Crown.pin x i b) hx
  refine ⟨S,n,fun y h => c _ ?_⟩
  intro j hj
  by_cases e : j = i
  · simp [Crown.pin,e]
  simpa [Crown.pin,e] using h j hj

theorem thin.spend (d : thin tag f k) (stop : atBit f i b = flat false)
    (out : gone tag (atBit f i (!b)) (tag i)) :
    thin tag (atBit f i (!b)) (k-1) := by
  intro x hx
  obtain ⟨S,n,c⟩ := d (Crown.pin x i (!b)) hx
  have mem : tag i ∈ S := by
    by_contra no
    have zero : f (Crown.pin x i b) = false := congrFun stop x
    refine Bool.false_ne_true (zero.symm.trans (c _ ?_))
    intro j hj
    have ne : j ≠ i := by rintro rfl; exact no hj
    simp [Crown.pin,ne]
  refine ⟨S.erase (tag i),?_,?_⟩
  · rw [card_erase_of_mem mem]; omega
  intro y hy
  let z : Input I := fun j => if tag j = tag i then x j else y j
  rw [out y z (by intro j hj; simp [z,hj])]
  apply c (Crown.pin z i (!b))
  intro j hj
  by_cases e : j = i
  · simp [Crown.pin,e]
  by_cases m : tag j = tag i
  · simp [Crown.pin,e,z,m]
  simpa [Crown.pin,e,z,m] using hy j (mem_erase.mpr ⟨m,hj⟩)

end Direct.GraphGate
