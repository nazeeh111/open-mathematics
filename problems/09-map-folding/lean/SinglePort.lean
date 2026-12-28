import PortContact

/-! When the unique negative child is also the only immediate
child, every other transit lies behind both contacts. -/
namespace Morgan.Bank.Road
open Arches Sweep

structure Single (r : Road) (i j : Nat) : Prop extends Coupled r i j where
  path : ∀ k, k<r.len → r.Direct i k → k=j

variable {r : Road} {i j k x y a b b' : Nat}

theorem Single.branch (d : r.Single i j) (g : r.Good) (l : k<r.len)
    (h : r.transit i k) (n : k≠j) : r.transit j k := by
  obtain ⟨z,u,w,t⟩ := g.first_branch l h
  rw [d.path _ u w] at t
  exact t.resolve_left (Ne.symm n)

theorem nested_miss (t : r.contains i j) (h : r.face i=r.face j)
    (w : r.contains j k) (x y : Bool) :
    ¬inside (r.wall i x) (r.wall j x) (r.wall k y) := by
  have v := within_wall w y
  have s : r.wall i true < r.wall i false ↔ r.wall j true < r.wall j false := by
    simpa [face] using h
  unfold contains lo hi at t
  unfold lo hi at v
  unfold inside
  cases x <;> omega

theorem Good.clear_under (_g : r.Good) (_l : i≤r.len) (_u : y≤r.len)
    (s : r.side i= !r.side y) (t : r.dir i=true) (f : r.dir y=false)
    (w : r.contains i y) (b : r.Below i j ∨ r.Below j i)
    (h : r.contains j x) (a : r.transit k b') (v : y=k ∨ y=k+1)
    (e : x=k ∨ x=k+1) (n : x≠y) : r.clears i y b' := by
  have q : r.face i=r.face y := by
    unfold side at s
    rw [t,f] at s
    revert s
    cases r.face i <;> cases r.face y <;> decide
  have m (o : Nat) (z : limb b' o) (c d : Bool) :
      ¬inside (r.wall i c) (r.wall y c) (r.wall o d) := by
    obtain ⟨v1,v2,v3⟩ := a.covered z
    rcases (show v1=y ∨ v1=x by unfold limb at v2;omega) with rfl|rfl
    · exact nested_miss w q v3 c d
    have r1 := within_wall (h.trans v3) d
    have r2 := within_wall w c
    unfold Below at b
    unfold lo hi at b r1 r2
    unfold inside
    cases c <;> omega
  intro c d
  exact ⟨fun p => (m _ (.inl rfl) c d p).elim,fun p => (m _ (.inr rfl) c d p).elim⟩

theorem Single.links (d : r.Single i j) (c : r.Core) (l : k<r.len)
    (p : k%2=i%2) (x : k≠i) (y : k≠j) :
    r.clears i (j+1) k ∧ r.clears j (i+1) k := by
  by_cases q : r.transit i k
  · have g := c.good
    have f := d.branch g l q y
    have m := g.onSame (Nat.le_of_lt d.left) (Nat.le_of_lt d.right) d.goes.1
    have h := (g.separated d.left).mp d.pulse
    have u := d.pair.1
    have v := d.pair.2.1.2
    have z := g.child d.left d.right d.pulse d.goes.2
    obtain ⟨w,b⟩ := d.reverse g c.active
    have a1 := g.clear_under (i:=i) (y:=j+1) (by have := d.left;omega) d.right
      (by rw [g.flip d.right,Bool.not_not,m]) u (z.symm.trans v) w h b f
      (.inr rfl) (.inl rfl) (by omega)
    have a2 := g.clear_under (i:=i+1) (y:=j) d.left (Nat.le_of_lt d.right)
      (by rw [g.flip d.left,m]) (d.pulse.symm.trans u) v b (Or.symm h) w f
      (.inl rfl) (.inr rfl) (by omega)
    refine ⟨a1,fun a b => ?_⟩
    have t := a2 a b
    unfold Apart inside at t ⊢
    omega
  exact d.clear c.good l p x q

end Morgan.Bank.Road
