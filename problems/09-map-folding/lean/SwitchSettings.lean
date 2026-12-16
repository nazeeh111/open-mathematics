import SwitchDecode
import SwitchOrder

/-! The strip with changed directions is feasible exactly when the
original formula has a satisfying assignment setting all selected
variables to true. -/
namespace ThreeRows.Switch
open Stamps Encoding Transmission

variable {t l : Nat} {f : Formula t l} {s : Fin t → Bool} {r : Rank}
    {x : Nat}

theorem active_direction (i : Fin t) (on : s i) (k : Nat) (h : 5 ≤ k ∧ k ≤ 8) :
    direction s (V i k) = false := by
  unfold direction
  rw [selected_v _ _ (by omega),on,vmod i (by omega),east_v i (by omega)]
  have cases : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> decide

theorem Ready.arrows (h : Ready s l r) (old : FeasibleReading (program f) r)
    (bound : x+1 < total t l) :
    if direction s x then New s r x < New s r (x+1) else New s r (x+1) < New s r x := by
  by_cases p : Near s x
  · have step := h.close p
    obtain ⟨i,on,lo,hi⟩ := p
    have cases : x = V i 5 ∨ x = V i 6 ∨ x = V i 7 := by unfold V at *; omega
    rcases cases with rfl|rfl|rfl <;>
      rw [active_direction i on _ (by decide),if_neg (by decide)] <;> omega
  have away (i) (on : s i) : ¬ (V i 5 ≤ x ∧ x ≤ V i 7) := fun q => p ⟨i,on,q⟩
  by_cases end8 : ∃ i, s i ∧ x = V i 8
  · obtain ⟨i,on,rfl⟩ := end8
    rw [active_direction i on 8 (by decide),if_neg (by decide)]
    rw [show V i 8+1 = V i 9 from rfl]
    simp [New,swapped s i on (k := 8) (by decide),swapped s i on (k := 9) (by decide)]
    exact (h.run i on).1
  have fixed (y : Nat) (b : x ≤ y ∧ y ≤ x+1) : swap s y = y := by
    rcases moved s y with h|⟨i,on,e⟩
    · exact h
    have a := away i on
    have c : x ≠ V i 8 := fun eq => end8 ⟨i,on,eq⟩
    unfold V at *
    omega
  have same : direction s x = east t x := by
    unfold direction
    split
    · rename_i u
      obtain ⟨i,on,e⟩ := witness u.1
      have a := away i on
      have d := u.2
      unfold V at *
      omega
    · rfl
  have a := old.directions x bound
  simp only [New,fixed x (by omega),fixed (x+1) (by omega),same]
  simp only [program,Program.src,Program.dst] at a
  split at a <;> rename_i hi <;> simp only [hi,if_true,if_false] <;> exact a

theorem rewire (h : Ready s l r) (old : FeasibleReading (program f) r) :
    FeasibleReading (programWith f s) (New s r) := by
  refine ⟨fun _ _ a b d => h.unique a b d,?_,?_,?_⟩
  · intro i hi
    have a := h.arrows old hi
    simp only [programWith,redirected,Program.src,Program.dst]
    split at a <;> rename_i t <;> simp only [t,if_true,if_false] <;> exact a
  · intro i j hi hj ne same
    exact h.noncrossing hi hj ne same (old.pages i j hi hj ne same)
  · intro k i j hk hi hj a b
    apply old.tests k _ _ hk (within s hi) (within s hj)
    · change tile f k (swap s i) = .x
      rw [same_tile]
      exact a
    · change tile f k (swap s j) = .y
      rw [same_tile]
      exact b

theorem settings (f : Formula t l) (s : Fin t → Bool) :
    possible f s ↔ ∃ p, FeasibleReading (programWith f s) p := by
  constructor
  · rintro ⟨v,hv,sat⟩
    obtain ⟨R,z,a,b,sol,_,sp⟩ := complete_spaced f v hv
    have original := from_solution sol
    have m := flattened R z a b
    refine ⟨_,rewire ⟨original.distinct,?_⟩ original⟩
    intro i on
    rw [m.variableRank i 9 (by decide),m.variableRank i 6 (by decide),
      m.variableRank i 7 (by decide),m.variableRank i 8 (by decide),m.variableRank i 5 (by decide)]
    exact sp i (sat i on)
  · rintro ⟨_,h⟩
    exact decode h

end ThreeRows.Switch
