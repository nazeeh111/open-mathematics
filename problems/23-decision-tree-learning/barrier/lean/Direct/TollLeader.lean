import Direct.CrownReveal
import Direct.TollUnary

/-! A dominant bit inside a larger module forces the opposite cofactor to be constant. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I X : Type} [DecidableEq I] [Fintype I] {m : Bool → X → Bool}
    {Q : Bool → Fb I} {b : Bool}

theorem untouched {h : Fb I} (p : live h) :
    ¬strong (fun _ => h) := by
  intro s
  obtain ⟨x,t,y,d⟩ := edge_exists p
  have e : h x = !(!(h x)) := by cases h x <;> rfl
  exact d (((s (!(h x)) x e).2 t y).trans e.symm)

structure Internal (m : Bool → X → Bool) (Q : Bool → Fb I) : Prop where
  dominant : ∀ x, strong (fun t => Q (m t x))
  inside : ∀ x, rising (fun t => m t x)
  outside : ∀ y, Q false y = true → Q true y = true
  nonsingleton : ∃ t x v, m t x ≠ m t v

theorem Internal.prohibit (d : Internal m Q) (a : live (Q b)) (x : X) :
    ¬(m false x = b ∧ m true x = b) := by
  rintro ⟨u,v⟩
  have e : (fun t => Q (m t x)) = (fun _ => Q b) := by
    funext t
    cases t <;> simp [u,v]
  have p := d.dominant x
  rw [e] at p
  exact untouched a p

theorem Internal.pins (d : Internal m Q) (a : live (Q b)) :
    ∀ x, m (!b) x = !b := by
  intro x
  rcases unary (d.inside x) with id|⟨v,eq⟩
  · exact id _
  have ne : v ≠ b := by
    rintro rfl
    exact d.prohibit a x ⟨eq _,eq _⟩
  have h : v = !b := by cases v <;> cases b <;> simp_all
  exact (eq _).trans h

theorem Internal.other (d : Internal m Q) (a : live (Q b)) :
    Q (!b) = Crown.flat (!b) := by
  have no : ¬live (Q (!b)) := by
    intro p
    obtain ⟨t,x,y,e⟩ := d.nonsingleton
    have h := d.pins a
    have g := d.pins p
    apply e
    cases t <;> cases b <;> first | exact (h x).trans (h y).symm | exact (g x).trans (g y).symm
  obtain ⟨c,v⟩ := flat_of_dead no
  obtain ⟨x,t⟩ := live_values a (!b)
  rw [v]
  have w := d.outside x
  cases b <;> cases c <;> first | rfl | simp_all [Crown.flat]

end Direct.Toll
