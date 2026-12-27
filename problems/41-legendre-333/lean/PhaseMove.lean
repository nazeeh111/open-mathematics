import PhaseRates

/-! A cyclic action of order three on an unordered pair fixes each
member. We work modulo constant cyclic words after reduction at 13. -/
namespace Legendre.Trip.Phase
open Finset Eis
open AddMonoidAlgebra (single)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def move (m : M) (x : R) : R :=
  encode (fun j => phase (-m) * x (10*j))

@[simp] theorem move_at (m : M) (x : R) (j : C) :
    move m x j=phase (-m)*x (10*j) := encode_apply _ _

theorem phase_sum : ∀ x y : M, phase (x+y) = phase x * phase y := by decide
theorem phase_opp : ∀ x : M, conjugate (phase x) = phase (-x) := by decide
theorem phase_cancel : ∀ x : M, phase (-x)*phase x=1 := by decide
theorem phase_three : ∀ x : M, phase x * (phase x * phase x)=1 := by decide

theorem move_three (m : M) (x : R) : move m (move m (move m x)) = x := by
  ext j : 1
  simp only [move_at]
  rw [show (10:C)*(10*(10*j))=j by
    rw [← mul_assoc,← mul_assoc, show (10:C)*10*10=1 by decide,one_mul]]
  rw [← mul_assoc (phase (-m)) (phase (-m)) (x j),
    ← mul_assoc, phase_three, one_mul]

theorem move_add (m : M) (x y : R) : move m (x+y)=move m x+move m y := by
  ext i : 1
  simp only [move_at,coeff_add,mul_add]

theorem move_mul (m n : M) (x y : R) :
    move (m+n) (x*y)=move m x*move n y := by
  ext s : 1
  rw [move_at,times,times,mul_sum]
  obtain ⟨u,hu⟩ := unitMod (show Nat.Prime 37 by decide) _ (show (10:C)≠0 by decide)
  symm
  refine Fintype.sum_equiv (Units.mulLeft u) _ _ ?_
  intro i
  change (move m x i * move n y (s-i)) =
    phase (-(m+n)) * (x (↑u*i)*y (10*s-↑u*i))
  rw [move_at,move_at,hu,mul_sub,neg_add,phase_sum]
  ring

theorem move_adj (m : M) (x : R) : move (-m) (adj x)=adj (move m x) := by
  ext s : 1
  simp only [move_at,adj_apply,mul_neg,map_mul,phase_opp]

theorem fix_iff (x : R) (m : M) : move m x=x ↔ Rate x m := by
  constructor
  · intro h s
    have d := congrArg (fun y : R => y s) h
    dsimp only at d
    rw [move_at] at d
    calc
      x (10*s) = phase m * (phase (-m) * x (10*s)) := by
        rw [← mul_assoc,mul_comm (phase m),phase_cancel,one_mul]
      _ = phase m * x s := congrArg (phase m * ·) d
  · intro h
    ext s : 1
    rw [move_at,h s,← mul_assoc,phase_cancel,one_mul]

def ModFlat (x y : R) := Flat (proj (x-y))

theorem together {x y z : R} (a : ModFlat x y) (b : ModFlat y z) : ModFlat x z := by
  have w : x-z=(x-y)+(y-z) := by abel
  unfold ModFlat at *
  rw [w,map_add]
  intro i j
  rw [coeff_add,coeff_add,a i j,b i j]

theorem again {x y : R} (a : ModFlat x y) (m : M) :
    ModFlat (move m x) (move m y) := by
  intro i j
  have p := a (10*i) (10*j)
  simp only [proj_apply,coeff_sub] at p
  simp only [proj_apply,coeff_sub,move_at,← mul_sub,map_mul,p]

theorem swapped {x y : R} {m : M}
    (s : move m x + move m y=x+y)
    (p : move m x * move m y=x*y) : ModFlat (move m x) x := by
  have cross : (move m x-x)*(move m x-y)=0 := by
    linear_combination (move m x)*s-p
  have f : Flat (proj (move m x-x) * proj (move m x-y)) := by
    rw [← map_mul,cross,map_zero]
    exact fun _ _ => rfl
  rcases flat_factor f with k|k
  · exact k
  · have t : ModFlat (move m y) x := by
      unfold ModFlat
      rw [show move m y-x= -(move m x-y) by linear_combination s,map_neg]
      intro i j
      rw [coeff_neg,coeff_neg,k i j]
    have v : ModFlat (move m (move m x)) x := together (again k m) t
    have u := again v m
    rw [move_three] at u
    unfold ModFlat at *
    rw [← neg_sub x (move m x),map_neg]
    intro i j
    rw [coeff_neg,coeff_neg,u i j]

theorem cancel_edge {m n : M} {x y : R} (hx : move m x = x)
    (hne : ¬ Flat (proj x)) (f : ModFlat (move (m+n) (x*y)) (x*y)) :
    ModFlat (move n y) y := by
  unfold ModFlat at f
  rw [move_mul,hx,← mul_sub,map_mul] at f
  exact (flat_factor f).resolve_left hne

end
end Legendre.Trip.Phase
