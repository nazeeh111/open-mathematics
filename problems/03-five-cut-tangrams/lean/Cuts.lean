import Lean

/- Direct cut semantics. Pieces are nonempty contiguous words; the two lists
   contain exactly the original pieces, with multiplicity, in a new order. -/
namespace Tangrams

def CutWitness {α : Type} (w : List α) (k : Nat) : Prop :=
  ∃ pieces left right : List (List α),
    pieces.flatten = w ∧
    (∀ p ∈ pieces, p ≠ []) ∧
    pieces.length ≤ k + 1 ∧
    List.Perm pieces (left ++ right) ∧
    left.flatten = right.flatten ∧ left.flatten ≠ []

theorem cut_mono {α : Type} {w : List α} {k l : Nat}
    (h : CutWitness w k) (hkl : k ≤ l) : CutWitness w l := by
  obtain ⟨p, a, b, hp, hn, hk, he, hab, ha⟩ := h
  exact ⟨p, a, b, hp, hn, Nat.le_trans hk (Nat.add_le_add_right hkl 1), he, hab, ha⟩

theorem square {α : Type} (u : List α) (hu : u ≠ []) :
    CutWitness (u ++ u) 1 := by
  refine ⟨[u,u], [u], [u], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simpa using hu
  · simp
  · exact List.Perm.refl _
  · rfl
  · simpa using hu

end Tangrams

namespace Tangrams

def Factor {α : Type} (u w : List α) : Prop :=
  ∃ before after, w = before ++ u ++ after

def Avoids {α : Type} (w : List α) (k : Nat) : Prop :=
  ∀ u, Factor u w → ¬ CutWitness u k

theorem avoids_antitone {α : Type} {w : List α} {k l : Nat}
    (h : Avoids w l) (hkl : k ≤ l) : Avoids w k := by
  intro u hu hc
  exact h u hu (cut_mono hc hkl)

/- The finite obstruction interface is independent of how the exhaustive
   certificate is produced. Infinite avoidance means every finite prefix
   avoids the same direct cut definition. -/
def Prefix {α : Type} (w : Nat → α) (n : Nat) : List α :=
  (List.range n).map w

def InfiniteAvoids {α : Type} (w : Nat → α) (k : Nat) : Prop :=
  ∀ n, Avoids (Prefix w n) k

theorem finite_obstruction {α : Type} {n k : Nat}
    (h : ∀ w : List α, w.length = n → ¬ Avoids w k) :
    ¬ ∃ w : Nat → α, InfiniteAvoids w k := by
  rintro ⟨w, hw⟩
  exact h (Prefix w n) (by simp [Prefix]) (hw n)

#print axioms finite_obstruction
#print axioms cut_mono
#print axioms square
end Tangrams

namespace Tangrams
/- Every letter relabeling preserves direct cut witnesses, including
   noninjective relabelings. This allows canonical obstruction certificates. -/
theorem cut_map {α β : Type} (f : α → β) {w : List α} {k : Nat}
    (h : CutWitness w k) : CutWitness (w.map f) k := by
  obtain ⟨p, a, b, hp, hn, hk, he, hab, ha⟩ := h
  refine ⟨p.map (List.map f), a.map (List.map f), b.map (List.map f), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← List.map_flatten, hp]
  · intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    simpa using hn r hr
  · simpa using hk
  · simpa using he.map (List.map f)
  · rw [← List.map_flatten, ← List.map_flatten, hab]
  · rw [← List.map_flatten]
    simpa using ha
#print axioms cut_map
end Tangrams
