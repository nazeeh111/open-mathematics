import StateInputs

/-!
Two downstream checks of the physical statement. Three orthogonal
generalized Bell states meet the amplitude premises. Conversely,
complete success is impossible if two labels encode the same state.
-/

namespace LOCC.QuquartTree

/-- Three shifts of the four-dimensional maximally entangled state. -/
noncomputable def cyclicBell : Amplitudes := fun i a b =>
  if a + i.castSucc = b then (1 / 2 : ℂ) else 0

theorem cyclicBell_mixed (i : Fin 3) (a c : Fin 4) :
    ∑ b, cyclicBell i a b * star (cyclicBell i c b) =
      if a = c then (1/4:ℂ) else 0 := by
  simp only [cyclicBell, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases h : a = c
  · subst c
    norm_num
  · simp [h,Ne.symm h]

theorem cyclicBell_orthogonal (i j : Fin 3) (ne : i ≠ j) :
    ∑ a, ∑ b, star (cyclicBell i a b) * cyclicBell j a b = 0 := by
  have diff : i.castSucc ≠ j.castSucc := fun h => ne (Fin.ext (congrArg (Fin.val (n := 4)) h))
  apply Finset.sum_eq_zero
  intro a _
  simp only [cyclicBell,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp [diff]

theorem measured_injective {X : Input} (h : measured X) : Function.Injective X := by
  obtain ⟨A,B,C,D,_,_,_,_,p⟩ := h
  intro i j eq
  by_contra ne
  have a := p i i
  rw [eq, p j i] at a
  simp [ne] at a

#print axioms cyclicBell_mixed
#print axioms cyclicBell_orthogonal
#print axioms measured_injective

end LOCC.QuquartTree
