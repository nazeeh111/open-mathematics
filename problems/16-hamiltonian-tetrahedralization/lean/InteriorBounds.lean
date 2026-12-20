import Lean

/-!
Count the vertices of a list of four-element sets ordered by intersection.
The numerical estimates start from the incidences proved in Section 6.
-/
namespace InteriorBounds

def Joined (old : List Nat) : List (List Nat) → Prop
  | [] => True
  | f::fs => f.length = 4 ∧ (∃ x ∈ old, x ∈ f) ∧ Joined (f++old) fs

theorem grow (old f : List Nat) (four : f.length = 4)
    (meet : ∃ x ∈ old, x ∈ f) :
    ∃ ys : List Nat, ys.length = 3 ∧
      ∀ x : Nat, x ∈ f ++ old ↔ x ∈ ys ++ old := by
  obtain ⟨x, hx, hxf⟩ := meet
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hxf
  refine ⟨l ++ r, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons] at *
    omega
  · intro z
    simp only [List.mem_append, List.mem_cons]
    by_cases hz : z = x
    · subst z
      simp [hx]
    · simp [hz]

theorem union_bound (old : List Nat) (fs : List (List Nat))
    (h : Joined old fs) :
    ∃ xs : List Nat, xs.length = old.length + 3 * fs.length ∧
      ∀ z : Nat, z ∈ xs ↔ z ∈ old ∨ ∃ f ∈ fs, z ∈ f := by
  induction fs generalizing old with
  | nil =>
    refine ⟨old, ?_, ?_⟩ <;> simp
  | cons f fs ih =>
    obtain ⟨four, mt, next⟩ := h
    obtain ⟨ys, hl, he⟩ := grow old f four mt
    have aux (s t : List Nat) (eq : ∀ z, z ∈ s ↔ z ∈ t)
        (hs : Joined s fs) : Joined t fs := by
      clear ih next
      induction fs generalizing s t with
      | nil => trivial
      | cons g gs step =>
        obtain ⟨hg, ⟨z, hz, hzg⟩, tail⟩ := hs
        refine ⟨hg, ⟨z, (eq z).mp hz, hzg⟩, step (g++s) (g++t) ?_ tail⟩
        exact fun z => by simp only [List.mem_append, eq z]
    obtain ⟨xs, len, mem⟩ := ih (ys++old) (aux _ _ he next)
    refine ⟨xs, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons] at *
      omega
    · intro z
      rw [mem, ← he]
      simp only [List.mem_append, List.mem_cons, or_and_right,
        exists_or, exists_eq_left]
      simp [or_assoc, or_left_comm, or_comm]

theorem support_bound (f : List Nat) (fs : List (List Nat))
    (hf : f.length = 4) (hs : Joined f fs) :
    ∃ xs : List Nat, xs.length = 3 * (f::fs).length + 1 ∧
       ∀ z : Nat, z ∈ xs ↔ ∃ g ∈ f::fs, z ∈ g := by
  obtain ⟨xs, hl, h⟩ := union_bound f fs hs
  refine ⟨xs, ?_, ?_⟩
  · simp only [List.length_cons]; omega
  · intro z
    rw [h]
    simp

theorem paths (k h n b r : Nat)
    (vertices : n ≤ 3*h+1) (exceptional : b ≤ 4*n+2*r)
    (limit : 2*(2*k-2*b)+b ≤ 3*k) :
    k ≤ 36*h+12+6*r := by omega

theorem construction (k : Nat) (pos : 1 ≤ k) : 2*(3*k-1) = 6*k-2 := by omega

#print axioms grow
#print axioms union_bound
#print axioms support_bound
#print axioms paths
#print axioms construction
end InteriorBounds
