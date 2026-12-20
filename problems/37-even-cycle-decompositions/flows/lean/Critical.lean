import Forced

namespace FourFlows.Critical

/-- Counting without requiring the list to be duplicate free. -/
theorem fourMem {I : Type} (l : List I) (u v w t : I)
    (a : u ∈ l) (b : v ∈ l) (c : w ∈ l) (d : t ∈ l)
    (uv : v ≠ u) (uw : w ≠ u) (ut : t ≠ u)
    (vw : w ≠ v) (vt : t ≠ v) (wt : t ≠ w) : 4 ≤ l.length := by
  classical
  have b1 := (List.mem_erase_of_ne uv).mpr b
  have c1 := (List.mem_erase_of_ne uw).mpr c
  have d1 := (List.mem_erase_of_ne ut).mpr d
  have c2 := (List.mem_erase_of_ne vw).mpr c1
  have d2 := (List.mem_erase_of_ne vt).mpr d1
  have d3 := (List.mem_erase_of_ne wt).mpr d2
  have l1 := List.length_erase_of_mem a
  have l2 := List.length_erase_of_mem b1
  have l3 := List.length_erase_of_mem c2
  have h := List.length_pos_of_mem d3
  omega

/-- Four translates, each blocked. Each index rules out at most
    one translate, since the direction is nonzero on that group. -/
theorem fourHit {I : Type} (l : List I) (miss : Value → I → Prop)
    (blocks : ∀ x, ∃ i, i ∈ l ∧ miss x i)
    (unique : ∀ i, i ∈ l → ∀ x y, miss x i → miss y i → x=y) :
    4 ≤ l.length := by
  obtain ⟨u,a,hu⟩ := blocks (false,false)
  obtain ⟨v,b,hv⟩ := blocks (false,true)
  obtain ⟨w,c,hw⟩ := blocks (true,false)
  obtain ⟨t,d,ht⟩ := blocks (true,true)
  have sep {i j : I} {x y : Value} (hi : i ∈ l)
      (hx : miss x i) (hy : miss y j) (hn : x ≠ y) : j ≠ i := by
    intro h
    subst j
    exact hn (unique i hi x y hx hy)
  exact fourMem l u v w t a b c d (sep a hu hv (by decide)) (sep a hu hw (by decide))
    (sep a hu ht (by decide)) (sep b hv hw (by decide)) (sep b hv ht (by decide))
    (sep c hw ht (by decide))

theorem lastThree {I : Type} (l : List I) (small : l.length ≤ 3)
    (miss : Value → I → Prop)
    (unique : ∀ i, i ∈ l → ∀ x y, miss x i → miss y i → x=y) :
    ∃ x, ∀ i, i ∈ l → ¬ miss x i := by
  classical
  apply Classical.byContradiction
  intro h
  have bad (x : Value) : ∃ i, i ∈ l ∧ miss x i := by
    apply Classical.byContradiction
    intro notBad
    exact h ⟨x,fun i hi hz => notBad ⟨i,hi,hz⟩⟩
  have k := fourHit l miss bad unique
  omega

abbrev zero : Value := (false,false)

def shift (u c : Value) (b : Bool) : Value :=
  if b then (u.1 ^^ c.1, u.2 ^^ c.2) else u

/-- At a subgroup that the direction sees, zero restrictions of
    two translates force the same correction. -/
theorem uniqueShift {D : Type} (base : D → Value) (dir : D → Bool)
    (seen : ∃ v, dir v = true) (x y : Value)
    (hx : ∀ v, shift (base v) x (dir v) = zero)
    (hy : ∀ v, shift (base v) y (dir v) = zero) : x=y := by
  obtain ⟨v,h⟩ := seen
  have eq := (hx v).trans (hy v).symm
  rw [h] at eq
  have cancel : ∀ p q r : Bool, (p ^^ q) = (p ^^ r) → q = r := by decide
  apply Prod.ext
  · exact cancel (base v).1 _ _ (congrArg Prod.fst eq)
  · exact cancel (base v).2 _ _ (congrArg Prod.snd eq)

/-- An affine value prescription on independent representatives in two
    copies suffices, coordinate by coordinate, to hit every new group. -/
theorem corrected (l r u v : Bool)
    (target : (u ^^ v) = !(l ^^ r)) :
    (l ^^ u) = true ∨ (r ^^ v) = true := by
  revert l r u v
  decide

theorem deletionRank (r r' size : Nat) (inc : r' ≤ r) (pos : 1 ≤ size)
    (gap : size-1+2*r < size+2*r') : r' = r := by omega

end FourFlows.Critical
