import CentralMotion

/-! The projected cuts form a tree. The edges are indexed by
central steps. Moving along the input gives a walk, and the
net charge for an edge separates its two endpoints on every
walk that omits this edge. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p h x y u v : Nat}

theorem AgreeOnCentral.symm (f : r.AgreeOnCentral x y) : r.AgreeOnCentral y x :=
  fun _ z => (f _ z).symm

theorem Central.disjoint (b : r.Central p) (c : r.Core) (s : r.Central h)
    (d : h≠p) : r.netCharge p (h+1)=r.netCharge p h :=
  b.net_off c s.within fun z => d (s.own.unique z c s b s.within)

theorem Core.walk_step (c : r.Core) (l : k<r.len) :
    r.AgreeOnCentral k (k+1) ∨
      ∃ p, r.Central p ∧ r.Unbroken p k ∧ r.PairedCuts p k := by
  by_cases w : ∃ h, r.Central h ∧ r.touch h k
  · obtain ⟨h,z,f⟩ := w
    obtain ⟨p,a,_,d⟩ := last_central c z f
    exact .inr ⟨p,a,d,d.paired c a.toBranch l⟩
  left
  intro h b
  exact stationary r (.inl rfl : limb k k) (.inr rfl) (fun e => w ⟨h,b,.inl e⟩)
    (fun d => w ⟨h,b,.inr d⟩)

/-- The endpoints are projected vectors. A path can change the
representative of either endpoint and can traverse an edge either way. -/
inductive CutPath (r : Road) (allowed : Nat → Prop) : Nat → Nat → Prop
  | stay {x y} : r.AgreeOnCentral x y → r.CutPath allowed x y
  | edge {p} : allowed p → r.Central p → r.CutPath allowed p (p+1)
  | reverse {x y} : r.CutPath allowed x y → r.CutPath allowed y x
  | join {x y z} : r.CutPath allowed x y → r.CutPath allowed y z → r.CutPath allowed x z

theorem Core.connected (c : r.Core) (l : x≤r.len) :
    r.CutPath (fun _ => True) 0 x := by
  induction x with
  | zero => exact .stay (fun _ _ => rfl)
  | succ x ih =>
    apply CutPath.join (ih (by omega))
    rcases c.walk_step l with a|⟨p,b,_,f⟩
    · exact .stay a
    obtain ⟨y,w,d⟩ := f.2 x (.inl rfl)
    obtain ⟨z,g,e⟩ := f.2 (x+1) (.inr rfl)
    apply CutPath.join (.stay d.symm)
    refine CutPath.join ?_ (.stay e)
    rcases w with rfl|rfl <;> rcases g with rfl|rfl
    · exact .stay (fun _ _ => rfl)
    · exact .edge trivial b
    · exact .reverse (.edge trivial b)
    · exact .stay (fun _ _ => rfl)

theorem CutPath.respects {allowed : Nat → Prop} (f : r.CutPath allowed x y)
    (c : r.Core) (b : r.Central p) (no : ¬allowed p) :
    r.netCharge p x=r.netCharge p y := by
  induction f with
  | stay a => exact a.net_eq b
  | edge u z => exact (b.disjoint c z (by rintro rfl;exact no u)).symm
  | reverse _ ih => exact ih.symm
  | join _ _ ih jh => exact ih.trans jh

theorem Central.bridge (b : r.Central p) (c : r.Core) :
    ¬r.CutPath (fun h => h≠p) p (p+1) := by
  intro f
  have u := f.respects c b (fun h => h rfl)
  exact (b.net_move c b.within).mpr b.own u.symm

#print axioms Core.walk_step
#print axioms Core.connected
#print axioms Central.bridge

end Morgan.Bank.Road
