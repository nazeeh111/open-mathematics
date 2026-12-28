import CentralForest

/-! A signed difference of coordinates separates the two sides of
each retained step. Subtract the contributions from its first
retained descendants. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p h x y : Nat}

open Classical in
noncomputable def contribution (r : Road) (p x h : Nat) :=
  if r.NextCentral p h then r.weight h * r.wind x h else 0

noncomputable def netCharge (r : Road) (p x : Nat) :=
  r.weight p * r.wind x p - total (r.contribution p x) r.len

theorem AgreeOnCentral.net_eq (w : r.AgreeOnCentral x y) (s : r.Central p) :
    r.netCharge p x=r.netCharge p y := by
  have z : r.contribution p x=r.contribution p y := by
    funext h
    unfold contribution
    split
    · next b => rw [w _ b.1]
    rfl
  rw [netCharge,netCharge,w p s,z]

theorem Central.change (z : r.Central p) (a : r.Active) (k : Nat) :
    r.weight p * r.wind (k+1) p - r.weight p * r.wind k p = r.subtree p k := by
  rw [← Int.mul_sub,a.weighted_change z.within z.pulse,if_pos z.pos]

theorem contributions_change (c : r.Core) (l : k<r.len)
    (d : r.NextCentral p h) (v : r.touch h k) :
    total (r.contribution p (k+1)) r.len =
      total (r.contribution p k) r.len + r.weight k := by
  let f := fun j => r.contribution p (k+1) j - r.contribution p k j
  have at_h : f h=r.weight k := by
    simp only [f,contribution,if_pos d,d.1.change c.active,subtree_on v]
  have off (j : Nat) (_b : j<r.len) (ne : j≠h) : f j=0 := by
    unfold f contribution
    split
    · next w =>
        have u : ¬r.touch j k := fun z => ne (w.unique d c l z v)
        rw [w.1.change c.active,subtree_off u]
    exact Int.sub_self _
  have t := total_one d.1.within off
  have e := total_plus f (r.contribution p k) r.len
  have s : (fun j => f j + r.contribution p k j) = r.contribution p (k+1) := by
    funext j
    exact Int.sub_add_cancel _ _
  rw [s,t,at_h,Int.add_comm (r.weight k)] at e
  exact e

theorem contributions_still (a : r.Active)
    (no : ∀ h, r.Central h → r.transit p h → ¬r.touch h k) :
    total (r.contribution p (k+1)) r.len=total (r.contribution p k) r.len := by
  apply total_same
  intro h _
  unfold contribution
  split
  · next d =>
      have z := d.1.change a k
      rw [subtree_off (no _ d.1 d.2.1)] at z
      omega
  rfl

#print axioms contributions_change
#print axioms AgreeOnCentral.net_eq
end Morgan.Bank.Road
