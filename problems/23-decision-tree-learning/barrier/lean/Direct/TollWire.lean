import Direct.TollExpose
import Direct.CrownTree

/-! Compare the gate with its composition by a diagonal copy of each input. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {q : Fb J} {f : Fb I} {S : J → Finset I} {g : J → Fb I}

def wire (r : I → J) : UniformBarrier.Tree I → UniformBarrier.Tree J
  | .leaf b => .leaf b
  | .ask i u v => .ask (r i) (wire r u) (wire r v)

omit [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J] in
theorem wire_cherries (r : I → J) (t : UniformBarrier.Tree I) :
    cherries (wire r t) = cherries t := by
  induction t <;> simp_all [wire,cherries]

omit [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J] in
theorem wire_value (r : I → J) (t : UniformBarrier.Tree I) (x : Input J) :
    (wire r t).run x = t.run (fun i => x (r i)) := by
  induction t <;> simp_all [wire,UniformBarrier.Tree.run]

theorem comparison (r : I → J) (real : ∀ y, f (fun i => y (r i)) = q y) :
    V q ≤ V f := by
  obtain ⟨t,e,p⟩ := realizes_Ch (V_realized f)
  have val : (wire r t).run = q := by funext x; rw [wire_value,e,real]
  have h := V_compare (wire r t)
  rwa [val,wire_cherries,p] at h

omit [DecidableEq J] [Fintype J] [Fintype I] [DecidableEq I] in
theorem Independent.wiring (d : Independent S g) (j₀ : J) :
    ∃ r : I → J, ∀ j, ∀ i ∈ S j, r i = j := by
  have choice (i : I) : ∃ j, ∀ u, i ∈ S u → j = u := by
    by_cases p : ∃ j, i ∈ S j
    · obtain ⟨j,h⟩ := p
      exact ⟨j,fun k hk => by_contra fun ne => d.separate _ _ ne _ h hk⟩
    exact ⟨j₀,fun k hk => (p ⟨_,hk⟩).elim⟩
  choose r hr using choice
  exact ⟨r,fun j i => hr i j⟩

omit [DecidableEq I] [Fintype I] in
theorem diagonal {f : Fb I} (a : live f) (inc : increasing f) (b : Bool) :
    f (fun _ => b) = b := by
  obtain ⟨x,h⟩ := live_values a b
  cases b
  · apply Bool.eq_false_iff.mpr
    intro p
    have u := inc _ x (by simp) p
    rw [h] at u
    contradiction
  exact inc x _ (by simp) h

theorem Independent.logical (d : Independent S g) (a : ∀ j, live (g j))
    (inc : ∀ j, increasing (g j)) (law : ∀ x, f x = q (fun i => g i x)) : V q ≤ V f := by
  by_cases nonempty : Nonempty J
  · obtain ⟨j₀⟩ := nonempty
    obtain ⟨r,hr⟩ := d.wiring j₀
    apply comparison r
    intro y
    rw [law]
    apply congrArg q
    funext j
    apply Eq.trans _ (diagonal (a j) (inc j) (y j))
    exact d.localize j _ _ fun i hi => congrArg y (hr j _ hi)
  have p : ¬live q := by
    rintro ⟨x,y,e⟩
    exact e (congrArg q (funext fun i => (nonempty ⟨i⟩).elim))
  obtain ⟨c,eq⟩ := flat_of_dead p
  rw [eq,V_flat]
  exact Nat.zero_le _

end Direct.Toll
