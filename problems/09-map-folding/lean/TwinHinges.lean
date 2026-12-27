import TwinColumns

namespace Morgan.Bank.Road
open Arches

variable {r : Road} {i j k m : Nat} {a b : Bool}

theorem Good.lift (g : r.Good) (hk : k < r.len) (hm : m < r.len)
    (e : k%2=m%2) (d : k ≠ m ∨ a ≠ b)
    (p q t s : Bool) :
    Apart (twin (r.wall k a) p a) (twin (r.wall (k+1) a) q a)
      (twin (r.wall m b) t b) (twin (r.wall (m+1) b) s b) := by
  apply twin_apart (g.along hk hm e d)
  all_goals
    apply g.ne <;> first | omega | (rcases d with u|u; exact .inl (by omega); exact .inr u)

theorem Good.tip (g : r.Good) (k : Nat) (a b : Bool) :
    Apart (r.doubled.wall r.len a) (r.doubled.wall (r.len+1) a)
      (r.doubled.wall k b) (r.doubled.wall (k+1) b) := by
  have e := g.phase_flip (i:=r.len) (by unfold last; omega)
  have t : r.ix (r.len+1) = r.ix r.len := by unfold ix last; rw [if_neg (by omega),if_pos (by omega)]; omega
  simp only [doubled,t,e]
  exact end_edge ..

theorem Good.pairs (g : r.Good) (li : i < r.last) (lj : j < r.last)
    (e : i%2=j%2) (d : i ≠ j ∨ a ≠ b) :
    Apart (r.doubled.wall i a) (r.doubled.wall (i+1) a)
      (r.doubled.wall j b) (r.doubled.wall (j+1) b) := by
  by_cases p : i=r.len
  · subst i; exact g.tip ..
  by_cases q : j=r.len
  · subst j
    apply swap (g.tip i b a)
    all_goals
      intro t
      have z := (g.dual_unique (by omega) (by omega) t).1
      omega
  let edge := fun k => if k<r.len then k else r.last-(k+1)
  have h : edge i < r.len ∧ edge j < r.len ∧ edge i%2=edge j%2 := by
    unfold edge last
    unfold last at li lj
    split <;> split <;> omega
  obtain ⟨x,y,z⟩ := h
  have hi : (i < r.len ∧ r.ix i=edge i ∧ r.ix (i+1)=edge i+1) ∨
      (r.len<i ∧ r.ix i=edge i+1 ∧ r.ix (i+1)=edge i) := by
    unfold edge ix last
    unfold last at li
    split <;> (repeat' split) <;> omega
  have hj : (j < r.len ∧ r.ix j=edge j ∧ r.ix (j+1)=edge j+1) ∨
      (r.len<j ∧ r.ix j=edge j+1 ∧ r.ix (j+1)=edge j) := by
    unfold edge ix last
    unfold last at lj
    split <;> (repeat' split) <;> omega
  by_cases f : edge i ≠ edge j ∨ a ≠ b
  · rcases hi with ⟨_,r₁,r₂⟩|⟨_,r₁,r₂⟩ <;>
      rcases hj with ⟨_,s₁,s₂⟩|⟨_,s₁,s₂⟩ <;> simp only [doubled,r₁,r₂,s₁,s₂]
    · exact g.lift x y z f ..
    · exact apart_flip₂ (g.lift x y z f ..)
    · exact apart_flip (g.lift x y z f ..)
    · exact apart_flip (apart_flip₂ (g.lift x y z f ..))
  have kl : edge i = edge j := by apply Classical.byContradiction; intro h; exact f (.inl h)
  have ab : a=b := by apply Classical.byContradiction; intro h; exact f (.inr h)
  subst b
  have ne : i≠j := d.resolve_right (by simp)
  have step : i+j+1=r.last := by
    unfold edge last at kl
    unfold last at li lj ⊢
    split at kl <;> split at kl <;> omega
  have r₁ : r.ix i=r.ix (j+1) := by unfold ix; unfold last at step ⊢; (repeat' split) <;> omega
  have r₂ : r.ix (i+1)=r.ix j := by unfold ix; unfold last at step ⊢; (repeat' split) <;> omega
  have s₁ := opposite_phase (Nat.le_of_lt li) (show j+1 ≤ r.last from lj)
    (show i ≠ j+1 by omega) r₁
  have s₂ := opposite_phase (show i+1 ≤ r.last from li) (Nat.le_of_lt lj)
    (show i+1 ≠ j by omega) r₂
  have u : r.ix i ≠ r.ix (i+1) := by
    rcases hi with ⟨_,v,w⟩|⟨_,v,w⟩ <;> omega
  have l := g.ne (a:=a) (b:=a) (ix_limit ..) (ix_limit ..) (.inl u)
  simp only [doubled,← r₁,← r₂,s₁,s₂,g.phase_flip li,Bool.not_not]
  exact double_edge l ..

theorem Good.double (g : r.Good) : r.doubled.Good :=
  ⟨fun u v h => g.dual_unique u v h,fun u v h => g.dual_seam u v h,
   fun u v h t => g.pairs u v h t,
   fun l => by rw [g.dual_side,g.dual_side,g.phase_flip l]⟩

end Morgan.Bank.Road
