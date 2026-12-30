import ProbeTest

/-! A straight step labels a group consisting of itself when positive and its immediate negative children. A signed coordinate changes on exactly that group. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p h x y : Nat}

def Member (r : Road) (p k : Nat) : Prop :=
  (p=k ∧ r.dir p=true) ∨ r.Port p k

def signedCut (r : Road) (x p : Nat) : Int :=
  if r.dir p then r.weight p * r.wind x p else -(r.weight p * r.wind x p)

open Classical in
noncomputable def childCut (r : Road) (p x h : Nat) : Int :=
  if r.Direct p h then r.signedCut x h else 0

noncomputable def groupCut (r : Road) (p x : Nat) : Int :=
  r.signedCut x p - total (r.childCut p x) r.len

theorem EqualWind.group (w : r.EqualWind x y) (c : r.Core) (s : r.Branch p) :
    r.groupCut p x = r.groupCut p y := by
  have e (h : Nat) (l : h<r.len) (u : r.straight h) :
      r.signedCut x h = r.signedCut y h := by rw [signedCut,signedCut,w h l u]
  rw [groupCut,groupCut,e p s.within s.pulse]
  congr 1
  apply total_same
  intro h l
  unfold childCut
  split
  · next d => exact e h l (c.good.child s.within l s.pulse d.1.2)
  rfl

theorem Active.step_value (c : r.Active) (m : p<r.len) (s : r.straight p) (k : Nat) :
    r.signedCut (k+1) p - r.signedCut k p =
    if r.dir p then r.subtree p k else r.signal p k := by
  have z := c.weighted_change m s k
  rw [Int.mul_sub] at z
  unfold signedCut
  cases u : r.dir p <;> simp [u] at z ⊢ <;> omega

theorem Active.value_below (c : r.Active) (m : p<r.len) (s : r.straight p)
    (d : r.transit p k) :
    r.signedCut (k+1) p - r.signedCut k p = r.weight k := by
  rw [c.step_value m s,subtree_on (.inr d),signal_on d]
  split <;> rfl

theorem Active.value_off (c : r.Active) (m : p<r.len) (s : r.straight p)
    (d : ¬r.touch p k) :
    r.signedCut (k+1) p - r.signedCut k p = 0 := by
  rw [c.step_value m s,subtree_off d,signal_off (show ¬r.transit p k from fun h => d (.inr h))]
  split <;> rfl

theorem Core.child_change (c : r.Core) (s : r.Branch p) (l : k<r.len)
    (m : h<r.len) (v : r.Direct p h) (f : r.touch h k) :
    total (r.childCut p (k+1)) r.len - total (r.childCut p k) r.len =
      r.signedCut (k+1) h - r.signedCut k h := by
  rw [← total_difference,total_one m (by
    intro j u ne
    unfold childCut
    split
    · next d =>
      exact c.active.value_off u (c.good.child s.within u s.pulse d.1.2)
        (fun t => ne (c.good.branch_unique s.within s.pulse l u m d v t f))
    simp)]
  simp [childCut,v]

open Classical in
theorem Core.group_change (c : r.Core) (s : r.Branch p) (l : k<r.len) :
    r.groupCut p (k+1) - r.groupCut p k =
      (if r.Member p k then r.weight k else 0) := by
  classical
  have t : r.groupCut p (k+1) - r.groupCut p k =
      (r.signedCut (k+1) p - r.signedCut k p) -
        (total (r.childCut p (k+1)) r.len - total (r.childCut p k) r.len) := by
    unfold groupCut
    omega
  rw [t]
  by_cases d : r.transit p k
  · obtain ⟨h,m,v,f⟩ := c.good.first_branch l d
    rw [c.active.value_below s.within s.pulse d,c.child_change s l m v f]
    have z := c.good.child s.within m s.pulse v.1.2
    rcases f with rfl|f
    · rw [c.active.step_value m z,subtree_on (.inl rfl),signal_off (no_self r h)]
      cases u : r.dir h <;> simp [Member,Port,d.diff,v,u]
    have no : ¬r.Member p k := by
      rintro (⟨a,_⟩|⟨a,_⟩)
      · exact d.diff a
      exact a.2 h m v.1 f
    rw [c.active.value_below m z f,Int.sub_self,if_neg no]
  have t0 : total (r.childCut p (k+1)) r.len - total (r.childCut p k) r.len=0 := by
    rw [← total_difference]
    apply total_nil
    intro j u
    unfold childCut
    split
    · next v =>
      apply c.active.value_off u (c.good.child s.within u s.pulse v.1.2)
      rintro (rfl|b)
      · exact d v.1
      exact d (v.1.trans b)
    simp
  have no : ¬r.Port p k := fun w => d w.1.1
  rw [t0,Int.sub_zero,c.active.step_value s.within s.pulse,signal_off d]
  by_cases w : p=k
  · subst k
    rw [subtree_on (.inl rfl)]
    cases u : r.dir p <;> simp [Member,no,u]
  rw [subtree_off (show ¬r.touch p k from fun v => d (v.resolve_left w))]
  simp [Member,no,w]

#print axioms Core.group_change
end Morgan.Bank.Road
