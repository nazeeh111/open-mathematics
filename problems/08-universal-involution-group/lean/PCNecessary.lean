import PCBasis
import PCEqOverlap
import PCRank

/-!
Necessary equations from the universal group. The quotient can have
new involutions. All substitutions below are made before applying the
homomorphism to the quotient.
-/

namespace UniversalInvolutionGroup.PC.Certificate

open ColourDescent

variable {A : Type} {G : GroupLaws A} (f : U.Surjection G)
variable {m : Nat} {L : G.Linear} {p e : Nat}
local infixr:70 " * " => G.mul

def images (f : U.Surjection G) := fun i => f.π (basis i)

theorem map_conj (x y : G4) : f.π (U.conj x y) = G.conj (f.π x) (f.π y) := by
  unfold GroupLaws.conj
  rw [f.mul,f.inv,f.mul]

theorem map_fourth {x : G4} (h : fourth U.mul x = U.one) :
    fourth G.mul (f.π x) = G.one := by
  unfold fourth square at *
  rw [← f.mul,← f.mul,h,f.one]

theorem short_adjust (R : Rules G (images f) 0 m L delta) (x a : Ix) :
    ∃ e, Adjust G m L (f.π (U.conj (basis x) (basis a)))
      (repr G (images f) (short x a)) e := by
  rw [map_conj,short]
  rcases Nat.lt_trichotomy x.val a.val with h|h|h
  · have xa : x < a := h
    rw [if_neg (Fin.ne_of_lt xa), Nat.max_eq_right (Nat.le_of_lt h),
      Nat.min_eq_left (Nat.le_of_lt h)]
    have hc := above_corr xa
    rw [repr_push G (images f) x (hc.of_le (Nat.le_succ_of_le h)), G.comm_conj_right]
    have e : G.comm (f.π (basis x)) (f.π (basis a)) =
        G.comm (f.π (basis a)) (f.π (basis x)) := by
      rw [← f.comm,← f.comm,M.sq_symm (basis_sq x) (basis_sq a)]
    rw [e]
    exact ⟨_,(R.row a x (Nat.zero_le _) xa).left _⟩
  · have eq : x = a := Fin.ext h
    subst a
    rw [if_pos rfl,repr_single,G.conjugate_fixed (show G.Commutes (f.π (basis x))
      (f.π (basis x)) from rfl)]
    exact ⟨0,.refl _⟩
  · have ax : a < x := h
    rw [if_neg (Ne.symm (Fin.ne_of_lt ax)), Nat.max_eq_left (Nat.le_of_lt h),
      Nat.min_eq_right (Nat.le_of_lt h)]
    exact ⟨_,R.conjugate (Nat.zero_le _) ax⟩

theorem squareTwice_sound (R : Rules G (images f) 0 m L delta) {l : List Nat}
    {x : G4} (hx : fourth U.mul x = U.one)
    (rel : Adjust G m L (f.π x) (value G (images f) l) e)
    (ok : squareTwice l = some p) : L.φ p = G.one := by
  unfold squareTwice at ok
  split at ok
  · cases ok
  · rename_i w a first
    split at ok
    · cases ok
    · rename_i u b second
      split at ok
      · rename_i zero
        subst u
        cases ok
        have one := (R.run_sound (well_all _) first).2
        have two := (R.run_sound (well_all _) second).2
        rw [value_append] at one
        rw [eval_two,repr_zero] at two
        have t := ((rel.square.trans one).square.trans two)
        rw [Nat.zero_xor] at t
        have hp : fourth G.mul (f.π x) = G.one := map_fourth f hx
        change square G.mul (square G.mul (f.π x)) = _ at hp
        rw [hp] at t
        exact t.closed
      · cases ok

theorem simple_eq (R : Rules G (images f) 0 m L delta) (x a y b : Ix)
    (ok : answer (.simple x a y b) = some p) : L.φ p = G.one := by
  have h := M.pair _ _ (U.conj_square_one (basis_sq x) (basis a))
    (U.conj_square_one (basis_sq y) (basis b))
  obtain ⟨e,u⟩ := short_adjust f R x a
  obtain ⟨d,v⟩ := short_adjust f R y b
  refine squareTwice_sound f R h (e:=e ^^^ d) ?_ ok
  change Adjust G m L (f.π (U.mul _ _)) _ _
  rw [eval_two,f.mul]
  exact u.mul v

theorem bracket_eq (R : Rules G (images f) 0 m L delta) (x a y b z c : Ix)
    (ok : answer (.bracket x a y b z c) = some p) : L.φ p = G.one := by
  have hx := U.conj_square_one (basis_sq x) (basis a)
  have hy := U.conj_square_one (basis_sq y) (basis b)
  have hz := U.conj_square_one (basis_sq z) (basis c)
  have h := M.pair _ _ (M.pair _ _ hx hy) hz
  obtain ⟨e,u⟩ := short_adjust f R x a
  obtain ⟨d,v⟩ := short_adjust f R y b
  obtain ⟨q,w⟩ := short_adjust f R z c
  refine squareTwice_sound f R h (e:=0 ^^^ q) ?_ ok
  change Adjust G m L (f.π (U.mul (square U.mul (U.mul _ _)) _)) _ _
  rw [square,f.mul,f.mul,f.mul]
  simp only [value_cons,value_nil,G.mulOne,← G.assoc]
  have t := (u.mul v).square.mul w
  simp only [square, ← G.assoc] at t
  exact t

theorem orbit_eq (R : Rules G (images f) 0 m L delta) (z j k y b : Ix)
    (ok : answer (.orbit z j k y b) = some p) : L.φ p = G.one := by
  rw [answer] at ok
  split at ok
  · rename_i allowed
    have h := M.pair _ _ (square_orbit z allowed) (U.conj_square_one (basis_sq y) (basis b))
    obtain ⟨e,u⟩ := short_adjust f R z k
    obtain ⟨d,v⟩ := short_adjust f R z j
    obtain ⟨q,w⟩ := short_adjust f R y b
    refine squareTwice_sound f R h (e:=(e ^^^ d) ^^^ q) ?_ ok
    change Adjust G m L (f.π (U.mul _ _)) _ _
    rw [f.mul,f.mul,f.mul]
    simp only [value_cons,value_nil,G.mulOne,repr_single, ← G.assoc]
    have t := ((u.mul v).left (f.π (basis z))).mul w
    simp only [← G.assoc] at t
    exact t
  · cases ok

theorem answer_sound (R : Rules G (images f) 0 m L delta) (q : Query)
    (ok : answer q = some p) : L.φ p = G.one := by
  cases q with
  | triangle i j k =>
    rw [answer] at ok
    split at ok
    · rename_i h
      exact R.overlap_eq h.1 h.2.1 h.2.2 ok
    · cases ok
  | simple x a y b => exact simple_eq f R x a y b ok
  | bracket x a y b z c => exact bracket_eq f R x a y b z c ok
  | orbit z j k y b => exact orbit_eq f R z j k y b ok

end UniversalInvolutionGroup.PC.Certificate
