import PhaseField

/-! Zero products of the three triple words imply missing blocks.
The energy budgets exclude one missing block in each word. -/
namespace Legendre.Trip.Phase
open Finset Eis
noncomputable section
set_option maxHeartbeats 1200000

def triple (a : SignWord) : R := part a 0 * part a 1 * part a (-1)

def Missing (a : SignWord) :=
  part a 0=0 ∨ part a 1=0 ∨ part a (-1)=0

def totalMass (a : SignWord) :=
  normE (total (part a 0)) + normE (total (part a 1)) + normE (total (part a (-1)))

def mass (a : SignWord) := en (part a 0) + en (part a 1) + en (part a (-1))

theorem total_eq {a b : SignWord} (h : Full a b) : totalMass a + totalMass b = 167 := by
  have u := congrArg (fun v : R => (total v).re) (full_budget h)
  simpa only [totalMass,budget,powR,map_add,map_mul,total_adj,map_ofNat,add_re,sq_re,
    num_re] using u

theorem mass_eq {a b : SignWord} (h : Full a b) : mass a + mass b = 167 := by
  have u := congrArg (fun v : R => (v 0).re) (full_budget h)
  simpa only [mass,budget,powR,coeff_add,add_re,val_en,coeff_num,if_true,num_re] using u

theorem missing_mass {a : SignWord} (ha : signs a) (p : Missing a) : mass a ≤ 74 := by
  have z : en 0=0 := by simp [en,normE]
  have x := en_le (word_ok ha 0)
  have y := en_le (word_ok ha 1)
  have w := en_le (word_ok ha (-1))
  unfold mass
  rcases p with p|p|p <;> rw [p,z] <;> linarith

theorem flat_zero {a : SignWord} (ha : signs a) {i : N}
    (h : Flat (proj (part a i))) (q : normE (total (part a i)) ≤ 167) :
    part a i=0 := by
  have c (s : C) := flat_part ha h s 0
  have f : total (part a i) = 37 * part a i 0 := by
    change (∑ s, part a i s) = _
    calc
      _ = ∑ _ : C, part a i 0 := sum_congr rfl (fun j _ => c j)
      _ = _ := by simp [C,ZMod.card,nsmul_eq_mul]
  have z : normE (37:I) = 1369 := by decide
  rw [f,sq_mul,z] at q
  have e : part a i 0=0 := (sq_eq _).mp (by have p := sq_nn (part a i 0); omega)
  exact Finsupp.ext (fun j => by rw [c j,e,coeff_zero])

theorem missing {a : SignWord} (ha : signs a) (bound : totalMass a ≤ 167)
    (p : triple a=0) : Missing a := by
  have f : Flat (proj (part a 0)*proj (part a 1)*proj (part a (-1))) := by
    rw [← map_mul,← map_mul,← triple,p,map_zero]
    exact fun _ _ => rfl
  have x := sq_nn (total (part a 0))
  have y := sq_nn (total (part a 1))
  have z := sq_nn (total (part a (-1)))
  unfold totalMass at bound
  rcases flat_factor f with g|g
  · rcases flat_factor g with k|k
    · exact Or.inl (flat_zero ha k (by linarith))
    · exact Or.inr (Or.inl (flat_zero ha k (by linarith)))
  · exact Or.inr (Or.inr (flat_zero ha g (by linarith)))

theorem total_nonneg (a : SignWord) : 0 ≤ totalMass a :=
  add_nonneg (add_nonneg (sq_nn _) (sq_nn _)) (sq_nn _)

theorem product_ne {a b : SignWord} (h : Full a b)
    (p : triple a=0) (q : triple b=0) : False := by
  have e := total_eq h
  have r := missing_mass h.1 (missing h.1 (by linarith [total_nonneg b]) p)
  have s := missing_mass h.2.1 (missing h.2.1 (by linarith [total_nonneg a]) q)
  linarith [mass_eq h]

end
end Legendre.Trip.Phase
