import ClockedMachine

/-! Exact assignment for a run, with no unsupported flags. Together
with forced this gives the tableau equivalence for an arbitrary clock. -/
namespace ThreeRows.Bounded.Tableau
open Bits

variable (m : Machine) (w : Word) (b : Nat → Bool)

def event : Key → Prop
  | .bit t => b t = true
  | .head t i q => (m.run w b t).pos = i ∧ (m.run w b t).state.val = q
  | .cell t i a => ((m.run w b t).tape i).val = a
  | .active t i q a =>
    (m.run w b t).pos = i ∧ (m.run w b t).state.val = q ∧
    ((m.run w b t).tape i).val = a

noncomputable def witness : Valuation := by
  classical
  exact fun k => decide (∃ x : Key, x.id = k ∧ event m w b x)

theorem on_iff (x : Key) : On (witness m w b) x ↔ event m w b x := by
  simp only [On,witness,decide_eq_true_eq]
  constructor
  · rintro ⟨y,h,e⟩
    rwa [← key_unique h]
  · exact fun e => ⟨x,rfl,e⟩

theorem bit_at (t : Nat) : witness m w b (Key.bit t).id = b t := by
  have h := on_iff m w b (.bit t)
  unfold On at h
  simp only [event] at h
  cases x : b t <;> simp_all

theorem complete {T} (accept : m.final (m.run w b T).state = true) :
    Constraints m w T (witness m w b) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [on_iff]
    exact ⟨rfl,rfl⟩
  · intro i _
    rw [on_iff]
    rfl
  · intro t ht i hi q a
    unfold Transitions
    simp only [on_iff, event, bit_at]
    refine ⟨fun h ha => ⟨h.1,h.2,ha⟩,?_,?_⟩
    · intro c
      have next (e : (m.run w b t).pos = i)
          (st : (m.run w b t).state.val = q.val)
          (r : ((m.run w b t).tape i).val = a.val)
          (k : b t = c) :
          (m.run w b (t+1)).pos = move (m.step q a c).way i ∧
          (m.run w b (t+1)).state = (m.step q a c).target ∧
          (m.run w b (t+1)).tape i = (m.step q a c).write := by
        simp [Machine.run,Machine.advance,e,Fin.ext st,Fin.ext r,k]
      constructor
      · rintro ⟨e,st,r⟩ k
        have y := next e st r k
        exact ⟨y.1,congrArg Fin.val y.2.1⟩
      · rintro ⟨e,st,r⟩ k
        exact congrArg Fin.val (next e st r k).2.2
    · intro j _ ne h read
      simp only [Machine.run,Machine.advance,h.1,if_neg ne,read]
  · intro i hi q reject
    apply Bool.eq_false_iff.mpr
    intro bad
    have h := (on_iff m w b (.head T i q.val)).mp bad
    have same : (m.run w b T).state = q := Fin.ext h.2
    rw [same,reject] at accept
    contradiction

theorem corresponds (p : Poly) :
    m.language p w ↔ ∃ v, Constraints m w (p.atN w.size) v := by
  constructor
  · rintro ⟨b,acc⟩
    exact ⟨_,complete m w b acc⟩
  · rintro ⟨v,ok⟩
    exact ⟨_,sound ok⟩

end ThreeRows.Bounded.Tableau
