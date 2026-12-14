import PinnedForcing

/-! Read a valid partial assignment without assuming any order
within the unobserved part of a variable block. -/
namespace ThreeRows.Pins
open Encoding Stamps Transmission
variable {t l : Nat} {f : Formula t l} {s : Setting t} {r : Rank}

theorem local_of_reading (h : FeasibleReading (layout f s) r)
    {R center : Nat} {a : Rows t} {c : Rows l} (m : Extracted r R center a c)
    {i : Fin t} {b : Bool} (d : s i = some b) : LocalPin b (a i) := by
  have step (x : Nat) (hx : x < 9) : V i x+1 < total t l := by unfold V total; omega
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx y hy e
    by_cases eq : x = y
    · exact eq
    have ne := h.distinct (V i x) (V i y) (var_total l i hx) (var_total l i hy)
      (by unfold V; omega)
    rw [m.variableRank _ _ hx,m.variableRank _ _ hy] at ne
    exact False.elim (ne e)
  · intro x hx he
    have k := tagged (f := f) (d := eastward s) h (.var i)
      (var_total l i (x := 0) (by decide)) (var_total l i hx) rfl ⟨x,he,hx,rfl⟩
    rwa [m.variableRank _ _ (by decide),m.variableRank _ _ hx] at k
  · intro j hj
    have o := h.directions _ (step j hj)
    simp only [Program.src,Program.dst,layout,redirected,pinned d hj] at o
    rw [show V i j+1 = V i (j+1) from rfl] at o
    split at o <;> rename_i eq <;>
      rw [m.variableRank _ _ (by omega),m.variableRank _ _ (by omega)] at o <;>
      simp [eq,o]
  · intro x hx y hy ne e
    have a := h.pages _ _ (step x hx) (step y hy) (by unfold V; omega)
      (by unfold V; omega)
    rw [show V i x+1 = V i (x+1) from rfl,show V i y+1 = V i (y+1) from rfl,
      m.variableRank _ _ (by omega),m.variableRank _ _ (by omega),
      m.variableRank _ _ (by omega),m.variableRank _ _ (by omega)] at a
    exact a

theorem decode (h : FeasibleReading (layout f s) r) : Possible f s := by
  obtain ⟨R,z,a,c,m⟩ := extract t l r
  have tests := comparisons_on (f := f) (d := eastward s) h m
  have free (i : Fin t) (e : s i = none) : Local 2 (a i) :=
    variable_local_on (f := f) (d := eastward s) h m i (fun _ hj => unpinned e (by omega))
  have clause (j : Fin l) : Local 3 (c j) :=
    clause_local_on (f := f) (d := eastward s) h m j
      (fun x _ => outside _ (by unfold C Encoding.z; omega))
  refine ⟨fun i => (s i).getD (decide (a i 1 < a i 7)),?_,fun i b e => by simp [e]⟩
  intro j
  obtain ⟨k,hk⟩ := three_gate (clause j)
  refine ⟨k,?_⟩
  have occ := tests.2 j k
  have sep := tests.1 (f.name j k) j
  dsimp only
  cases sign : f.positive j k
  · rw [sign] at occ
    change a (f.name j k) 5 + c j (signal k.val) < R at occ
    cases e : s (f.name j k) with
    | none => exact decide_eq_false (fun p => two_gate (free _ e) p (by omega))
    | some b =>
      cases b
      · rfl
      · have := on (local_of_reading h m e)
        omega
  · rw [sign] at occ
    change a (f.name j k) 1 + c j (signal k.val) < R at occ
    cases e : s (f.name j k) with
    | none => exact decide_eq_true (by omega)
    | some b =>
      cases b
      · have := off (local_of_reading h m e)
        omega
      · rfl

end ThreeRows.Pins
