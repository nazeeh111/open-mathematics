import RimExposure

/-! Even an index beyond the contact interval must reach both
sides if its coordinate at the first contact is nonzero.
Here the subtree includes its own root. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p q x y h m : Nat}

theorem Rim.wider (b : r.Rim p x y) (t : r.NearArm p m) (c : r.Core)
    (l : k<r.len) (s : r.straight k)
    (nz : r.wind x k≠0) :
    (∃ u, u<x ∧ r.touch k u) ∧ (∃ v, y<v ∧ v<r.len ∧ r.touch k v) := by
  obtain ⟨e,f⟩ := b.extreme_wind t c
  constructor
  · apply Classical.byContradiction
    intro no
    have u : x≤k := Nat.le_of_not_gt fun g => no ⟨k,g,.inl rfl⟩
    have z : total (r.signal k) x=0 := no_contribution (fun j h q => no ⟨j,h,.inr q⟩)
    apply nz
    rw [wind,crossing,if_neg (by omega),z,Int.mul_zero]
  apply Classical.byContradiction
  intro no
  have v : k≤y := Nat.le_of_not_gt fun g => no ⟨k,g,l,.inl rfl⟩
  have d : ∀ n, y<n → n≤r.len → total (r.signal k) (y+1)=total (r.signal k) n := by
    intro n
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro g h
      by_cases eq : y=n
      · subst n;rfl
      have z : ¬r.transit k n := fun q => no ⟨n,by omega,h,.inr q⟩
      rw [total_step (r.signal k) n,signal_off z,Int.add_zero]
      exact ih (by omega) (by omega)
  apply nz
  rw [e _ l s,← f _ l s,wind,crossing,if_pos (by omega),d _ b.bound (Nat.le_refl _),
    Int.sub_self,Int.mul_zero]

theorem SameGap.sides (d : r.SameGap p q) (c : r.Core)
    (t : r.Twig p) (l : q<r.len) (n : ¬r.Tip q) :
    (q<p → r.wind q p=r.wind p p ∧ r.wind (q+1) p=r.wind p p) ∧
    (p<q → r.wind q p=r.wind (p+1) p ∧ r.wind (q+1) p=r.wind (p+1) p) := by
  constructor
  · intro h
    have z (x : Nat) (a : q≤x) (b : x≤p) : r.wind x p=r.wind p p := by
      apply t.still c b
      intro k b1 b2 w
      have g := w.resolve_left (by rintro ⟨r1,_⟩;omega)
      have := (d k (t.leaves k (by have := t.within;omega) g)).mp b2
      omega
    exact ⟨z _ (by omega) (by omega),z _ (by omega) (by omega)⟩
  intro h
  have z (x : Nat) (a : p<x) (b : x≤q+1) : r.wind x p=r.wind (p+1) p := by
    symm
    apply t.still c a
    intro k b1 b2 w
    have g := w.resolve_left (by rintro ⟨r1,_⟩;omega)
    by_cases e : k=q
    · subst k
      have e1 := t.leaves q l g
      exact n e1
    have := (d k (t.leaves k (by omega) g)).mpr (by omega)
    omega
  exact ⟨z _ (by omega) (by omega),z _ (by omega) (by omega)⟩

#print axioms Rim.wider

end Morgan.Bank.Road
