import Direct.TollUnary

/-! Active exterior sections on a union agree and give commuting Boolean maps. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {X Y Z : Type} {m : X → Y → Bool} {n : X → Z → Bool}
    {P : Z → Bool → Bool} {Q : Y → Bool → Bool}
    {m₀ : X → Bool} {y : Y} {z : Z}

theorem Corners.open_cross (d : Corners m n P Q) (on : identityMap (P z))
    (v : varied (fun x => m x y)) : identityMap (Q y) := by
  apply forces_id (d.right y)
  intro b all
  obtain ⟨x,e⟩ := v.fiber (!b)
  have eq : (!b) = b :=
    (Eq.trans e.symm (on _).symm).trans ((d.law x y z).trans (all _))
  cases b <;> contradiction

structure Link (m : X → Y → Bool) (n : X → Z → Bool)
    (P : Z → Bool → Bool) (Q : Y → Bool → Bool) (u : X → Bool) : Prop where
  onto : varied u
  mrow : ∀ x y, m x y = Q y (u x)
  nrow : ∀ x z, n x z = P z (u x)
  commute : ∀ y z t, P z (Q y t) = Q y (P z t)

theorem Corners.bridge (d : Corners m n P Q)
    (left : ∃ y, varied (fun x => m x y)) (right : ∃ z, varied (fun x => n x z)) :
    ∃ u, Link m n P Q u := by
  obtain ⟨a,va⟩ := left
  obtain ⟨b,vb⟩ := right
  obtain ⟨r,e⟩ := d.active ⟨a,va⟩
  have pb := d.turn.open_cross e vb
  have qa := d.open_cross pb va
  have agree (x : X) : m x a = n x b :=
    (pb _).symm.trans ((d.law x a b).trans (qa _))
  have first (x : X) (y : Y) : m x y = Q y (m x a) := by
    rw [agree]
    exact (pb _).symm.trans (d.law _ _ _)
  have second (x : X) (z : Z) : n x z = P z (m x a) :=
    (qa _).symm.trans (d.law x a z).symm
  refine ⟨fun x => m x a,va,first,second,?_⟩
  intro y z t
  obtain ⟨x,tx⟩ := va.fiber t
  change m x a = t at tx
  rw [← tx,← first,← second]
  exact d.law _ _ _

theorem Corners.unique {P' : Z → Bool → Bool} {Q' : Y → Bool → Bool}
    (d : Corners m n P Q) (e : Corners m n P' Q')
    (left : ∃ y, varied (fun x => m x y)) (right : ∃ z, varied (fun x => n x z)) : P = P' := by
  obtain ⟨y,t⟩ := left
  obtain ⟨_,a⟩ := d.turn.active right
  obtain ⟨_,b⟩ := e.turn.active right
  have u := d.open_cross a t
  have v := e.open_cross b t
  funext z r
  obtain ⟨x,h⟩ := t.fiber r
  change m x y = r at h
  rw [← h,d.law,e.law,u _,v _]

end Direct.Toll
