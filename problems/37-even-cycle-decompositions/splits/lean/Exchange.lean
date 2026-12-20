import Std

/-!
Two lists suffice. Begin with the first list and replace an entry
by the second list whenever its value changes in a kernel direction.
Spanning is expressed by separation of functionals from zero.
-/

namespace Quartic.Exchange
variable {I U H : Type}

def spans (apply : H → U → Bool) (zero : H) (x : I → U × Bool) : Prop :=
  ∀ z : H, (∀ i, apply z (x i).1 = false) → z = zero

def fits (apply : H → U → Bool) (x : I → U × Bool) (a : H) : Prop :=
  ∀ i, apply a (x i).1 = (x i).2

theorem change [DecidableEq I] (apply : H → U → Bool) (zero : H) (add : H → H → H)
    (linear : ∀ a b v, apply (add a b) v = (apply a v ^^ apply b v))
    (x b : I → U × Bool) (a : H) (sol : fits apply x a)
    (wide : spans apply zero b) (short : ¬ spans apply zero x) :
    ∃ (i : I) (f : H), x i ≠ b i ∧ fits apply (fun j => if j = i then b j else x j) f := by
  classical
  obtain ⟨z, old, nz⟩ : ∃ z, (∀ i, apply z (x i).1 = false) ∧ z ≠ zero := by
    apply Classical.byContradiction
    intro fail
    apply short
    exact fun z h => Classical.byContradiction (fun n => fail ⟨z,h,n⟩)
  obtain ⟨i, hit⟩ : ∃ i, apply z (b i).1 = true := by
    apply Classical.byContradiction
    intro fail
    exact nz (wide z (fun i => Bool.eq_false_iff.mpr (fun e => fail ⟨i,e⟩)))
  have diff : x i ≠ b i := by
    intro eq
    rw [← eq,old] at hit
    contradiction
  by_cases h : apply a (b i).1 = (b i).2
  · refine ⟨i,a,diff,?_⟩
    intro j
    by_cases e : j = i
    · subst j
      simpa using h
    · simpa only [ite_eq_right e] using sol j
  · refine ⟨i,add a z,diff,?_⟩
    intro j
    by_cases e : j = i
    · subst j
      have done : apply (add a z) (b i).1 = (b i).2 := by
        rw [linear,hit]
        exact (show ∀ u v : Bool, u ≠ v → (u ^^ true) = v by decide) _ _ h
      simpa using done
    · simp only [ite_eq_right e,linear,old,sol j,Bool.xor_false]

theorem simultaneous [DecidableEq I] (apply : H → U → Bool) (zero : H) (add : H → H → H)
    (linear : ∀ a b v, apply (add a b) v = (apply a v ^^ apply b v))
    (allow : I → U × Bool → Prop)
    (x b : I → U × Bool) (first : ∀ i, allow i (x i)) (second : ∀ i, allow i (b i))
    (a : H) (sol : fits apply x a) (wide : spans apply zero b)
    (left : List I) (covers : ∀ i, x i ≠ b i → i ∈ left) :
    ∃ y f, (∀ i, allow i (y i)) ∧ fits apply y f ∧ spans apply zero y := by
  classical
  by_cases h : spans apply zero x
  · exact ⟨x,a,first,sol,h⟩
  obtain ⟨i,f,unlike,next⟩ := change apply zero add linear x b a sol wide h
  have hi := covers i unlike
  let y : I → U × Bool := fun j => if j = i then b j else x j
  have allowed (j : I) : allow j (y j) := by
    unfold y
    split
    · exact second j
    · exact first j
  have rest : ∀ j, y j ≠ b j → j ∈ left.erase i := by
    intro j hj
    have ne : j ≠ i := by intro e; subst j; exact hj (by simp [y])
    have mem : j ∈ left := covers j (by simpa only [y,ite_eq_right ne] using hj)
    exact (List.mem_erase_of_ne ne).mpr mem
  exact simultaneous apply zero add linear allow y b allowed second f next wide
    (left.erase i) rest
termination_by left.length
decreasing_by
  rw [List.length_erase_of_mem hi]
  have : 0 < left.length := List.length_pos_of_mem hi
  omega

end Quartic.Exchange
