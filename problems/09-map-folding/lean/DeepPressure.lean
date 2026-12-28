import GapChain

/-! Follow a nonzero coordinate to the last descendant that is
still on the nonzero side. For a cut earlier than this entire
side, that descendant must have an immediate exit. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p x y m h q : Nat}

structure LastInside (r : Road) (p x h : Nat) : Prop where
  bound : h<r.len
  mark : r.straight h
  live : r.Beyond p h
  value : r.wind x h≠0
  finish : ∀ j, j<r.len → r.Direct h j → r.Beyond p j → r.wind x j=0

theorem Core.last_inside (c : r.Core) (l : k<r.len) (s : r.straight k)
    (b : r.Beyond p k) (w : r.wind x k≠0) :
    ∃ h, r.touch k h ∧ r.LastInside p x h := by
  generalize d : r.spanSize k=n
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    by_cases r1 : ∃ j, j<r.len ∧ r.Direct k j ∧ r.Beyond p j ∧ r.wind x j≠0
    · obtain ⟨j,u,v,q,z⟩ := r1
      have := c.good.smaller_span u v.1
      obtain ⟨h,y,a⟩ := ih _ (by omega : r.spanSize j<n) u (c.good.child l u s v.1.2) q z rfl
      refine ⟨h,.inr ?_,a⟩
      rcases y with rfl|y
      · exact v.1
      exact v.1.trans y
    exact ⟨k,.inl rfl,⟨l,s,b,w,fun j u v q => Classical.byContradiction fun z =>
      r1 ⟨j,u,v,q,z⟩⟩⟩

theorem LastInside.exit (a : r.LastInside p x h) (c : r.Core)
    (early : ∀ k, k<r.len → r.Beyond p k → x<k) : ∃ y, r.Escape p h y := by
  apply Classical.byContradiction
  intro no
  have z (j : Nat) (l : j<r.len) (v : r.Direct h j) : r.Beyond p j :=
    Classical.byContradiction fun n => no ⟨j,a.bound,l,a.mark,v,a.live,n⟩
  have u := a.bound
  have b := early h u a.live
  have q : total (r.signal h) x=total (fun _ => (0:Int)) r.len := by
    apply c.good.prefix_ports u a.mark c.active (by omega)
    · intro j l d
      exact (balanced_iff _ _ _).mpr (a.finish _ l d (z _ l d))
    · intro j l d s
      have := early j l (z _ l d.1)
      omega
    exact fun _ _ _ => rfl
  apply a.value
  rw [total_nil (fun _ _ => rfl)] at q
  rw [wind,crossing,if_neg (by omega),q,Int.mul_zero]

#print axioms Core.last_inside
#print axioms LastInside.exit

end Morgan.Bank.Road
