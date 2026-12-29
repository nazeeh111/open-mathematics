import CutObstruction

/-! A cut is on one of the two sides of a positive step. For two distinct positive steps, every cut is on the side of the other step for at least one of them. This uses only the original walk, including repeated crossings. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p q x y : Nat}

/-- The group coordinate of q has the same value on either side
of a distinct positive step p. -/
theorem Core.other_side (c : r.Core) (s : r.Branch p) (t : r.Branch q)
    (b : r.dir p=true) (e : p≠q) (a : limb p x) :
    r.groupCut q x = r.groupCut q p := by
  rcases a with rfl|rfl
  · rfl
  exact (c.member_fixed t s.within (fun m => e (m.at_pos b).symm)).symm

theorem Member.other_side (v : r.Member p i) (c : r.Core)
    (s : r.Branch p) (t : r.Branch q) (b : r.dir p=true)
    (e : p≠q) (l : i<r.len) (a : limb i x) :
    r.groupCut q x = r.groupCut q p := by
  obtain ⟨y,k,d⟩ := v.arms (.inl ⟨rfl,b⟩) c s l s.within a
  exact (d.group c t).trans (c.other_side s t b e k)

theorem Core.side_step (c : r.Core) (s : r.Branch p) (t : r.Branch q)
    (b : r.dir p=true) (d : r.dir q=true) (e : p≠q) (l : i<r.len)
    (a : limb i x) (u : limb i y)
    (h : r.groupCut p x=r.groupCut p q ∨ r.groupCut q x=r.groupCut q p) :
    r.groupCut p y=r.groupCut p q ∨ r.groupCut q y=r.groupCut q p := by
  by_cases m : r.Member p i
  · exact .inr (m.other_side c s t b e l u)
  by_cases n : r.Member q i
  · exact .inl (n.other_side c t s d (Ne.symm e) l u)
  have f := c.member_fixed s l m
  have g := c.member_fixed t l n
  rcases a with rfl|rfl <;> rcases u with rfl|rfl <;> omega

theorem Core.sides (c : r.Core) (s : r.Branch p) (t : r.Branch q)
    (b : r.dir p=true) (d : r.dir q=true) (e : p≠q) (l : x≤r.len) :
    r.groupCut p x=r.groupCut p q ∨ r.groupCut q x=r.groupCut q p := by
  have u := s.within
  have v : ∀ y, y≤p →
      r.groupCut p y=r.groupCut p q ∨ r.groupCut q y=r.groupCut q p := by
    intro y o
    generalize f : p-y=n
    induction n generalizing y with
    | zero => exact .inr (by rw [show y=p by omega])
    | succ n ih =>
      exact c.side_step s t b d e (show y<r.len by omega) (.inr rfl) (.inl rfl)
        (ih (y+1) (by omega) (by omega))
  induction x with
  | zero => exact v 0 (Nat.zero_le _)
  | succ x ih =>
    exact c.side_step s t b d e (show x<r.len from l) (.inl rfl) (.inr rfl)
      (ih (by omega))

#print axioms Core.sides

end Morgan.Bank.Road
