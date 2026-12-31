import CutBlocks

/-! A nonempty gap made by removing pulses always permits a restart.
This holds after any number of divisions, including a change of
the starting cut between divisions. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {l v w u : List Nat} {x y p q : Nat}

/-- The gap before a retained pulse is either available or is an
original run of turns, with both adjacent pulses still present. -/
def LinkedGaps (r : Road) (v : List Nat) :=
  ∀ i ∈ v, r.FlatLower v i ∨ ∃ j ∈ v, r.successive j i

theorem LinkedGaps.rotate (h : r.LinkedGaps (v++w)) : r.LinkedGaps (w++v) := by
  have eq (k) : k∈w++v ↔ k∈v++w := by simp [or_comm]
  intro i m
  rcases h i ((eq i).mp m) with a|⟨j,b,t⟩
  · exact .inl (a.subset fun k e => (eq k).mp e)
  exact .inr ⟨j,(eq j).mpr b,t⟩

/-- The old predecessor cannot precede the entire piece or follow
it if this is an interior step of the piece, even across index zero. -/
theorem successive.in_piece (d : r.Tour x (u++(q::v)++w)) (m : i∈v)
    (h : j∈u++(q::v)++w) (s : r.successive j i) : j∈q::v := by
  have a := List.pairwise_append.mp d.order
  have b := List.pairwise_append.mp a.1
  have e := (List.pairwise_cons.mp b.2.1).1 i m
  have k : r.Branch q := d.steps _ (by simp)
  have t := s.2.2.2.2 q k.within k.pulse
  have y := s.1
  have f := d.steps j h
  have z := s.2.2.2.2 j f.within f.pulse
  rcases List.mem_append.mp h with l|l
  · rcases List.mem_append.mp l with o|o
    · have p := b.2.2 _ o q (by simp)
      unfold afterCut at p e
      omega
    exact o
  have p := a.2.2 i (by simp [m]) j l
  unfold afterCut at p e
  omega

theorem LinkedGaps.piece (h : r.LinkedGaps l) (d : r.Tour x l)
    (f : r.Piece (retained l) l v) : r.LinkedGaps v := by
  have t := f.tour d
  obtain ⟨u,w,rfl,_⟩ := f
  cases v with
  | nil => simp [LinkedGaps]
  | cons q v =>
    intro i m
    have incl (k) (z : k∈q::v) : k∈u++(q::v)++w :=
      List.mem_append.mpr (.inl (List.mem_append.mpr (.inr z)))
    rcases h i (incl _ m) with l|⟨j,b,s⟩
    · exact .inl (l.subset incl)
    rcases List.mem_cons.mp m with rfl|g
    · exact .inl t.start_on_first
    exact .inr ⟨j,s.in_piece d g b,s⟩

theorem BySplits.linked (a : r.BySplits x l) (c : r.Core) : r.LinkedGaps l := by
  induction a with
  | start =>
    intro i f
    by_cases h : i=0
    · rw [h]
      exact .inl c.tour.start
    have t := c.tour.steps i f
    obtain ⟨j,p,q,e⟩ := previous r (show 0<i by omega) c.first
    have b : r.Branch j := ⟨Nat.lt_trans p t.within,q⟩
    exact .inr ⟨j,b.in_full,p,t.within,q,t.pulse,e⟩
  | rotate _ _ ih => exact ih.rotate
  | piece v p _ ih => exact ih.piece (v.tour c) p

theorem LinkedGaps.least (a : r.LinkedGaps v) (s : i∈v)
    (m : ∀ j ∈ v, i≤j) : r.FlatLower v i := by
  rcases a _ s with h|⟨j,t,u⟩
  · exact h
  exact False.elim (Nat.not_lt_of_ge (m j t) u.1)

theorem LinkedGaps.missing (a : r.LinkedGaps v) (s : i∈v)
    (g : r.Branch k) (o : k<i) (m : ∀ j ∈ v, j<k ∨ i≤j) :
    r.FlatLower v i := by
  rcases a _ s with h|⟨j,t,u⟩
  · exact h
  have := m j t
  have := u.1
  have := u.2.2.2.2 k g.within g.pulse
  omega

#print axioms BySplits.linked
#print axioms LinkedGaps.missing

end Morgan.Bank.Road
