import GapChain

/-! For a negative parent with a positive child in its own gap,
look at the child's arm facing the parent in the input.
If the steps are consecutive straight steps, that arm and
both arms of the parent have the same cut coordinate at
the parent. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {e p q h x y : Nat}

def facing (q k y : Nat) := q<k ∧ y=k ∨ k<q ∧ y=k+1

def BareLink (r : Road) (q k : Nat) :=
  ∀ h, h<r.len → r.straight h → ¬(q<h ∧ h<k ∨ k<h ∧ h<q)

theorem Active.no_self_move (a : r.Active) (l : q<r.len)
    (b : r.straight q) (f : r.dir q=false) : r.wind (q+1) q=r.wind q q := by
  have v := a.weighted_change l b q
  rw [subtree_on (.inl rfl),signal_off (no_self _ _),if_neg (by simp [f]),Int.neg_zero] at v
  have := (Int.mul_eq_zero.mp v).resolve_left (nonzero_weight r q)
  omega

theorem HitPair.bare (z : r.HitPair e p i j q k) (c : r.Core) (s : r.Tip j)
    (no : ∀ h, i<h → h<j → r.straight h → ¬r.Tip h → h=q ∨ h=k) : r.BareLink q k := by
  intro h l m b
  have h1 := z.qleft
  have h2 := z.kleft
  have h3 := z.qright
  have h4 := z.kright
  have t : ¬r.Tip h := fun u => by have := z.gap c s u;omega
  have := no h (by omega) (by omega) m t
  omega

theorem BareLink.parent (g : r.BareLink q k) (c : r.Core) (l : q<r.len)
    (b : k<r.len) (w : r.straight q) (f : r.dir q=false) (a : limb q x)
    (h1 : facing q k y) : r.wind x q=r.wind y q := by
  have u := c.active.no_self_move l w f
  rcases h1 with ⟨h,hy⟩|⟨h,hy⟩
  · subst y
    have r1 : r.InRun (q+1) k := by
      intro z z1 z2
      have := g z z1 z2
      omega
    have e := r1.move_wind c.good l (Nat.le_of_lt b) q l w
    rcases a with rfl|rfl <;> omega
  subst y
  have r1 : r.InRun (k+1) q := by
    intro z z1 z2
    have := g z z1 z2
    omega
  have e := r1.move_wind c.good b (Nat.le_of_lt l) q l w
  rcases a with rfl|rfl <;> omega

#print axioms BareLink.parent

end Morgan.Bank.Road
