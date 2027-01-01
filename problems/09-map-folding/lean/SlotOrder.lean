import Visits

/-! Insert all selected columns into one slot, keeping the order within
each part. The slot is immediately before K, among stationary walls. -/
namespace Ribbon

noncomputable section
open Classical
variable {n i j k l x y z u v p a b c d : Nat} {w : Order}
variable {B : SetN} {s t : Bool}

variable {M P : SetN} {w' : Order} {K : Nat} {r u' : Bool}

structure Place (n : Nat) (w : Order) (M : SetN) (K : Nat) (w' : Order) : Prop where
  inj : ∀ {i j s t}, i≤n → j≤n → w' i s=w' j t → i=j ∧ s=t
  keep : ∀ {i j s t}, i≤n → j≤n → (M i ↔ M j) → (w' i s < w' j t ↔ w i s < w j t)
  cut : ∀ {i j s t}, i≤n → j≤n → ¬M i → M j → (w' i s < w' j t ↔ w i s < K)

def slot (a b K : Nat) := ¬ (a<K ↔ b<K)
def inSlot (w : Order) (i K : Nat) := slot (w i false) (w i true) K

theorem slot.symm : slot a b K ↔ slot b a K := by unfold slot;omega
theorem slot.range : slot a b K ↔ min a b < K ∧ K ≤ max a b := by unfold slot;omega
theorem slot.ref (c : a≠z) (d : b≠z) (k : K=z ∨ K=z+1) :
    slot a b K ↔ mid a b z := by
  unfold slot mid;omega

theorem boundN (f : Nat → Nat) (n : Nat) : ∃ b, ∀ i, i≤n → f i<b := by
  induction n with
  | zero => exact ⟨f 0+1,fun i l => by rw [show i=0 by omega];omega⟩
  | succ n ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨max b (f (n+1)+1),?_⟩
    intro i l
    by_cases t : i=n+1
    · subst i;omega
    have := h i (by omega);omega

theorem Legal.place (h : Legal n w) (M : SetN) (K : Nat) : ∃ w', Place n w M K w' := by
  obtain ⟨z,m⟩ := boundN (high w) n
  have d (i : Nat) (l : i≤n) (s : Bool) : w i s<z :=
    Nat.lt_of_le_of_lt (wall_bounds w i s).2 (m i l)
  let v := fun i s => if M i then K+w i s else if w i s<K then w i s else z+w i s
  refine ⟨v,?_,?_,?_⟩
  · intro i j s t a b e
    apply h.inj a b
    have := d i a s;have := d j b t
    unfold v at e
    split at e <;> (repeat' split at e) <;> omega
  · intro i j s t a b e
    have := d i a s;have := d j b t
    unfold v
    rw [e]
    split <;> (repeat' split) <;> omega
  intro i j s t a b c g
  have := d i a s;have := d j b t
  unfold v
  rw [if_neg c,if_pos g]
  split <;> omega

theorem Place.ne (e : Place n w M K w') (a : i≤n) (b : j≤n) (d : i≠j ∨ s≠t) :
    w' i s ≠ w' j t := by
  intro v
  have := e.inj a b v
  exact d.elim (· this.1) (· this.2)

theorem Place.right (e : Place n w M K w') (a : i≤n) (b : j≤n) (f : ¬M i) (g : M j) :
    w' j t < w' i s ↔ K ≤ w i s := by
  have u := e.cut (s:=s) (t:=t) a b f g
  have v := e.ne (s:=s) (t:=t) a b (.inl (fun z => f (z.symm ▸ g)))
  omega

theorem Place.mid (e : Place n w M K w') (a : i≤n) (b : j≤n) (c : k≤n)
    (u : M i ↔ M k) (v : M j ↔ M k) :
    Ribbon.mid (w' i s) (w' j t) (w' k r) ↔ Ribbon.mid (w i s) (w j t) (w k r) := by
  unfold Ribbon.mid
  rw [e.keep a c u,e.keep c b v.symm,e.keep b c v,e.keep c a u.symm]

theorem Place.inside (e : Place n w M K w') (a : i≤n) (b : j≤n) (c : k≤n)
    (u : ¬M i) (v : ¬M j) (f : M k) :
    Ribbon.mid (w' i s) (w' j t) (w' k r) ↔ slot (w i s) (w j t) K := by
  rw [Ribbon.mid.cut (e.ne a c (.inl fun z => u (z.symm ▸ f)))
    (e.ne b c (.inl fun z => v (z.symm ▸ f))),e.cut a c u f,e.cut b c v f]
  rfl

theorem Place.outside (e : Place n w M K w') (a : i≤n) (b : j≤n) (c : k≤n)
    (u : M i) (v : M j) (f : ¬M k) :
    ¬ Ribbon.mid (w' i s) (w' j t) (w' k r) := by
  unfold Ribbon.mid
  rw [e.cut c b f v,e.cut c a f u,e.right c a f u,e.right c b f v]
  omega

theorem Place.seam (e : Place n w M K w') (h : Legal n w)
    (a : i≤n) (b : j≤n) (d : i≠j) :
    free (w' i false) (w' i true) (w' j false) (w' j true) := by
  unfold free
  by_cases u : M i <;> by_cases v : M j
  · have t := iff_of_true u v
    rw [e.mid a a b t t,e.mid a a b t t]
    exact h.seam a b d
  · exact iff_of_false (e.outside a a b u u v) (e.outside a a b u u v)
  · rw [e.inside a a b u u v,e.inside a a b u u v]
  have t := iff_of_false u v
  rw [e.mid a a b t t,e.mid a a b t t]
  exact h.seam a b d

theorem Place.same (e : Place n w M K w') (h : Legal n w) (g : Legal n w')
    (a : i≤n) (b : j≤n) (t : M i ↔ M j) :
    encl w' i j ↔ encl w i j := by
  rw [← g.inside a b false,← h.inside a b false]
  exact e.mid a a b t t

theorem Place.encl (e : Place n w M K w') (g : Legal n w')
    (a : i≤n) (b : j≤n) (u : ¬M i) (v : M j) :
    Ribbon.encl w' i j ↔ inSlot w i K := by
  rw [← g.inside a b false]
  exact e.inside a a b u u v

theorem Place.contained (e : Place n w M K w') (g : Legal n w')
    (a : i≤n) (b : j≤n) (u : M i) (v : Ribbon.encl w' i j) : M j := by
  apply Classical.byContradiction
  intro f
  exact e.outside a a b u u f ((g.inside a b false).mpr v)

#print axioms Legal.place

end

end Ribbon
