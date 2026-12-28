import OpenArms
import ReadArc
import StripBoundary

/-! Recut a full walk at a reflex corner furnished by the pulse proof. -/
namespace Morgan.DiskWords
open Comb Disk

inductive Ride (v : Strip) : Nat → Word → Nat → Prop where
  | halt {i} (hi : i < v.period) : Ride v i [] i
  | more {i j a w} (hi : i < v.period) (e : token v (Comb.next v.period i) = a)
      (rest : Ride v (Comb.next v.period i) w j) : Ride v i (a::w) j

variable {v : Strip} {i j k : Nat} {x y w : Word}

theorem Ride.first (r : Ride v i x j) : i < v.period := by cases r <;> assumption
theorem Ride.last (r : Ride v i x j) : j < v.period := by induction r <;> assumption

theorem Ride.app (r : Ride v i x j) (s : Ride v j y k) : Ride v i (x++y) k := by
  induction r with
  | halt _ => exact s
  | more a b _ ih => exact .more a b (ih s)

theorem Ride.cut (r : Ride v i (x++y) k) : ∃ j, Ride v i x j ∧ Ride v j y k := by
  induction x generalizing i with
  | nil => exact ⟨_,.halt r.first,r⟩
  | cons a x ih =>
    cases r with
    | more f e u =>
      obtain ⟨j,l,s⟩ := ih u
      exact ⟨j,.more f e l,s⟩

theorem Ride.dir (r : Ride v i x j) : direction v j = run (direction v i) x := by
  induction r with
  | halt _ => rfl
  | @more i j a w hi e u ih =>
    have eq : previous v.period (Comb.next v.period i) = i := by
      unfold previous Comb.next
      split <;> (repeat' split) <;> omega
    have q := turn (v:=v) (by unfold Strip.period at hi; omega) u.first
    rw [eq,e] at q
    exact ih.trans (congrArg (fun p => run p w) q)

theorem Ride.arc {z : Nat} (t : Ride v i x j) (u : k < v.period)
    (e : readAt v.period k z = i) (l : 2 ≤ z)
    (b : z+x.length = v.period+1) :
    Arc (layout v k) z (layout v k).size x := by
  induction t generalizing z with
  | halt =>
    simp only [List.length_nil,Nat.add_zero] at b
    rw [show z = (layout v k).size by rw [whole_size,b]]
    exact .nil (Nat.le_refl _)
  | @more i j a w hi eq t ih =>
    rw [List.length_cons] at b
    have f : readAt v.period k (z+1) = Comb.next v.period i := by
      unfold readAt at e ⊢
      unfold Comb.next
      (repeat' split at e) <;> (repeat' split) <;> omega
    apply Arc.cell _ (ih f (by omega) (by omega))
    simp only [layout,if_neg (Nat.not_lt.mpr l),f,eq]

theorem Arc.unique {o : Outline} (a : Arc o i j x) (b : Arc o i j y) : x=y := by
  induction a generalizing y with
  | nil =>
    have := b.length
    cases y with
    | nil => rfl
    | cons => rw [List.length_cons] at this; omega
  | @cell i j w c e t ih =>
    cases b with
    | nil => have := t.le; omega
    | cell f r => simp only [e.symm.trans f,ih r]

def CutSuccess (v : Strip) := ∃ k, Anchor v k ∧ Opened (contour (layout v k))

theorem recut (r : Ride v i w i) (l : w.length = v.period)
    (d : direction v i = false) (a : Separated w) : CutSuccess v := by
  obtain ⟨x,y,p,q,z,s,rfl⟩ := a
  obtain ⟨j,L,R⟩ := r.cut
  have neg := L.dir
  obtain ⟨_,g⟩ := p.loose
  rw [d,g.endSign] at neg
  cases R with
  | more hj t u =>
    let k := Comb.next v.period j
    have hk : k < v.period := u.first
    have e : direction v k = true := by
      have prev : previous v.period k = j := by
        unfold k previous Comb.next
        split <;> (repeat' split) <;> omega
      rw [turn (by unfold Strip.period at hj; omega) hk,prev,neg,show token v k = 3 from t]
      rfl
    refine ⟨k,⟨by unfold Strip.period at hj; omega,hk,t,e⟩,y,z++x,q,s.join p,?_⟩
    have a := (u.app L).arc (k:=k) (z:=2) hk (by unfold readAt; split <;> omega)
      (by decide) (by simp only [List.length_append,List.length_cons] at l ⊢; omega)
    rw [List.append_assoc,List.cons_append] at a
    exact (arc_all _).unique (.cell rfl (.cell rfl a))

end Morgan.DiskWords
