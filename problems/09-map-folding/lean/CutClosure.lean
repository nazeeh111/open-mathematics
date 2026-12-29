import CutSelection

/-! Start with the first nonzero cut. Repeatedly include the coordinates needed at both ends of each step already included. This construction does not refer to a choice of partners. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {A : Nat → Prop} {x p : Nat}

/-- The least set supported at the cut 1 and closed at all its own steps. -/
inductive Needed (r : Road) : Nat → Prop
  | root {i} : r.Branch i → r.wind 1 i ≠ 0 → Needed r i
  | includeAt {i k x} : Needed r k → limb k x → r.Branch i →
      r.wind x i ≠ 0 → Needed r i

theorem Needed.step (s : r.Needed i) : r.Branch i := by
  cases s with
  | root d _ | includeAt _ _ d _ => exact d

theorem Needed.used (s : r.Needed i) : ∃ x, x≤r.len ∧ r.wind x i≠0 := by
  cases s with
  | root d f => exact ⟨_,Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) d.within),f⟩
  | includeAt u w _ f => exact ⟨_,w.bound u.step.within,f⟩

theorem Needed.closed (r : Road) : r.CutClosed r.Needed := by
  intro i s
  have h {y : Nat} (b : limb i y) : r.SupportedAt r.Needed y :=
    fun _ d e => Classical.byContradiction fun f => e (.includeAt s b d f)
  exact ⟨s.step,h (.inl rfl),h (.inr rfl)⟩

theorem Needed.first (r : Road) : r.SupportedAt r.Needed 1 :=
  fun _ d e => Classical.byContradiction fun f => e (.root d f)

theorem Needed.least (s : r.Needed i) (h : r.CutClosed A) (v : r.SupportedAt A 1) :
    A i := by
  induction s with
  | root a e => exact Classical.byContradiction fun b => e (v _ a b)
  | includeAt u w a e ih =>
    obtain ⟨_,f,g⟩ := h _ ih
    rcases w with rfl|rfl
    · exact Classical.byContradiction fun b => e (f _ a b)
    exact Classical.byContradiction fun b => e (g _ a b)

theorem Core.some_needed (c : r.Core) : ∃ i, r.Needed i := by
  apply Classical.byContradiction
  intro no
  have v : r.EqualWind 1 0 := fun i h s =>
    (Needed.first r i ⟨h,s⟩ (fun a => no ⟨i,a⟩)).trans (wind_zero _ _).symm
  have e := c.on_edge c.ends.1 v
  have := c.bound
  unfold external at e
  omega

theorem CutClosed.above (h : r.CutClosed A) (c : r.Core) (v : A i)
    (b : r.Branch p) (u : r.transit p i) : A p := by
  apply Classical.byContradiction
  intro no
  obtain ⟨_,x,y⟩ := h i v
  have t := c.active.value_below b.within b.pulse u
  simp [signedCut,y _ b no,x _ b no] at t
  exact nonzero_weight r i t.symm

#print axioms Needed.least
#print axioms CutClosed.above

end Morgan.Bank.Road
