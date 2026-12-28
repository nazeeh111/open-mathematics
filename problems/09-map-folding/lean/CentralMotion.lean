import CentralDifference

/-! An edge of the projected walk changes its own net charge
and no other. Every move has a unique label. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p q h x y : Nat}

theorem Central.net_on (z : r.Central p) (c : r.Core) (v : r.Unbroken p k) :
    r.netCharge p (k+1)-r.netCharge p k=r.weight k := by
  have d := z.change c.active k
  rw [subtree_on v.1] at d
  rw [netCharge,netCharge,contributions_still c.active v.2]
  omega

theorem Central.net_off (z : r.Central p) (c : r.Core)
    (l : k<r.len) (v : ¬r.Unbroken p k) : r.netCharge p (k+1)=r.netCharge p k := by
  have d := z.change c.active k
  unfold netCharge
  by_cases hit : r.touch p k
  · have b : ∃ h, r.Central h ∧ r.transit p h ∧ r.touch h k := by
      apply Classical.byContradiction
      exact fun no => v ⟨hit,fun _ g f y => no ⟨_,g,f,y⟩⟩
    obtain ⟨h,f,y⟩ := first_central c b
    rw [subtree_on hit] at d
    rw [contributions_change c l f y]
    omega
  rw [subtree_off hit] at d
  rw [contributions_still c.active (p:=p) (k:=k)
    (fun _ _ w y => hit (touch.compose (.inr w) y))]
  omega

theorem Central.net_move (z : r.Central p) (c : r.Core)
    (l : k<r.len) : r.netCharge p (k+1)≠r.netCharge p k ↔ r.Unbroken p k := by
  constructor
  · exact fun h => Classical.byContradiction fun u => h (z.net_off c l u)
  intro v q
  exact nonzero_weight _ k ((z.net_on c v).symm.trans (by rw [q,Int.sub_self]))

theorem Central.own (_z : r.Central p) : r.Unbroken p p := by
  refine ⟨.inl rfl,?_⟩
  intro h _ a f
  exact no_self r p (a.trans (f.resolve_left (Ne.symm a.diff)))

theorem Central.separates (z : r.Central p) (c : r.Core) :
    ¬r.AgreeOnCentral p (p+1) := by
  intro w
  exact (z.net_move c z.within).mpr z.own (w.net_eq z).symm

theorem Unbroken.unique (a : r.Unbroken p k) (b : r.Unbroken q k)
    (c : r.Core) (z : r.Central p) (w : r.Central q) (l : k<r.len) : p=q := by
  apply Classical.byContradiction
  intro ne
  rcases a.1 with f|f
  · subst k
    exact b.2 _ z (b.1.resolve_left (Ne.symm ne)) (.inl rfl)
  rcases b.1 with g|g
  · subst k
    exact a.2 _ w f (.inl rfl)
  rcases c.good.forest z.within w.within l z.pulse w.pulse f g ne with t|t
  · exact a.2 _ w t b.1
  exact b.2 _ z t a.1

#print axioms Central.net_move
#print axioms Unbroken.unique

end Morgan.Bank.Road
