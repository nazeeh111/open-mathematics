import Switch
import EncodeBackward

/-! Extracting an assignment with the required true variables. -/
namespace ThreeRows.Switch
open Encoding Stamps Transmission

variable {t l : Nat} {f : Formula t l} {s : Fin t → Bool} {r : Rank}

def programWith (f : Formula t l) (s : Fin t → Bool) :=
  redirected f (direction s)

def possible (f : Formula t l) (s : Fin t → Bool) :=
  ∃ v, Models f v ∧ ∀ i, s i = true → v i = true

theorem forced (h : FeasibleReading (programWith f s) r) (i : Fin t) (on : s i) :
    r (V i 7) < r (V i 5) := by
  have rev (k : Nat) (hk : k = 5 ∨ k = 6) :
      r (V i (k+1)) < r (V i k) := by
    have d : direction s (V i k) = false := by
      unfold direction
      rw [selected_v _ _ (by omega),on,vmod i (by omega),east_v i (by omega)]
      rcases hk with rfl|rfl <;> decide
    have bound : V i k+1 < (programWith f s).p := by
      change V i k+1 < total t l
      unfold V total; omega
    have a := h.directions _ bound
    simp only [Program.src,Program.dst,programWith,redirected,d,Bool.false_eq_true,if_false] at a
    exact a
  exact Nat.lt_trans (rev 6 (.inr rfl)) (rev 5 (.inl rfl))

theorem decode (h : FeasibleReading (programWith f s) r) :
    possible f s := by
  obtain ⟨R,z,a,b,m⟩ := extract t l r
  have tests := comparisons_on (f := f) (d := direction s) h m
  have variable_off (i : Fin t) (off : s i = false) : Local 2 (a i) :=
    variable_local_on (f := f) (d := direction s) h m i
      (fun _ hk => stable _ _ off (by omega))
  have clause (j : Fin l) : Local 3 (b j) :=
    clause_local_on (f := f) (d := direction s) h m j
      (fun x _ => ordinary _ _ (.inr (by unfold C Encoding.z; omega)))
  refine ⟨fun i => s i || decide (a i 1 < a i 7),?_,fun i hi => by simp [hi]⟩
  intro j
  obtain ⟨u,hu⟩ := three_gate (clause j)
  refine ⟨u,?_⟩
  have occ := tests.2 j u
  have sep := tests.1 (f.name j u) j
  cases sign : f.positive j u
  · rw [sign] at occ
    change a (f.name j u) 5 + b j (signal u.val) < R at occ
    have off : s (f.name j u) = false := by
      cases act : s (f.name j u)
      · rfl
      · have y := forced h _ act
        rw [m.variableRank _ _ (by decide),m.variableRank _ _ (by decide)] at y
        omega
    simp only [off,Bool.false_or]
    exact decide_eq_false (fun p => two_gate (variable_off _ off) p (by omega))
  · rw [sign] at occ
    change a (f.name j u) 1 + b j (signal u.val) < R at occ
    have low : a (f.name j u) 1 < a (f.name j u) 7 := by omega
    simp [low]

end ThreeRows.Switch
