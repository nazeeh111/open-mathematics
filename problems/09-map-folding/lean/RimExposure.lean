import GapChain

/-! In the positive case the two extreme cuts agree on every
coordinate. A nonzero coordinate at that cut forces a descendant
strictly before the first contact and another after the last. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p q x y m u v : Nat}

theorem Rim.extreme_wind (b : r.Rim p x y) (t : r.NearArm p m) (c : r.Core) :
    r.EqualWind x m ∧ r.EqualWind (y+1) m := by
  obtain ⟨l,h⟩ := b.near t c
  have u := (b.bounds t.within (.inl rfl)).1
  have w := t.within
  have hit : r.jump p p := .inl ⟨rfl,t.pos⟩
  have atP : r.slot p m p m := .inl ⟨rfl,rfl⟩
  exact ⟨t.toTwig.same_arm c t.arm (by omega : x<r.len) w
      (b.first.jump_of t.pos) hit (.inl rfl) t.arm l atP,
    t.toTwig.same_arm c t.arm b.bound w (b.last.jump_of t.pos)
      hit (.inr rfl) t.arm h atP⟩

theorem Rim.flat (b : r.Rim p x y) (t : r.Twig p) (c : r.Core)
    (l : k≤r.len) (a : k≤x ∨ y<k) : r.wind k p=0 := by
  rcases a with a|a
  · exact (t.still c (Nat.zero_le k) (fun j _ u z => b.left j (by omega) z.hit)).symm.trans
      (wind_zero r p)
  exact (t.still c l (fun j h u z => b.right j (by omega) u z.hit)).trans (wind_end t.within)

theorem Rim.inside (b : r.Rim p x y) (t : r.Twig p) (c : r.Core)
    (l : k<r.len) (a : r.Beyond p k) : x<k ∧ k<y := by
  have w : ¬k≤x := fun f => a.1 (b.flat t c (by omega) (.inl f))
  have z : ¬y<k+1 := fun f => a.2 (b.flat t c l (.inr f))
  omega

theorem Rim.straddles (b : r.Rim p x y) (t : r.NearArm p m) (c : r.Core)
    (l : k<r.len) (s : r.straight k) (a : r.Beyond p k)
    (nz : r.wind x k≠0) :
    (∃ u, u<x ∧ r.transit k u) ∧ (∃ v, y<v ∧ v<r.len ∧ r.transit k v) := by
  obtain ⟨u,v⟩ := b.inside t.toTwig c l a
  obtain ⟨e,f⟩ := b.extreme_wind t c
  constructor
  · apply Classical.byContradiction
    intro no
    have z : total (r.signal k) x=0 := no_contribution (fun j h q => no ⟨j,h,q⟩)
    apply nz
    rw [wind,crossing,if_neg (by omega),z,Int.mul_zero]
  apply Classical.byContradiction
  intro no
  have d : ∀ n, y<n → n≤r.len → total (r.signal k) (y+1)=total (r.signal k) n := by
    intro n
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro g h
      by_cases eq : y=n
      · subst n;rfl
      have z : ¬r.transit k n := fun q => no ⟨n,by omega,h,q⟩
      rw [total_step (r.signal k) n,signal_off z,Int.add_zero]
      exact ih (by omega) (by omega)
  apply nz
  rw [e _ l s,← f _ l s,wind,crossing,if_pos (by omega),d _ b.bound (Nat.le_refl _),
    Int.sub_self,Int.mul_zero]

#print axioms Rim.straddles

end Morgan.Bank.Road
