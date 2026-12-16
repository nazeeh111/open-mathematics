import OddSignArchive

/-! Evidence linking the parsed selector table to proofs about ordinary
integer correlations. Repeated and reversed masks retain their order. -/
namespace CheckedSelectorTable

open OddSignArchive MajoritySigns

structure Part (n : Nat) where
  text : String
  entries : List (Checked n)
  verified : parse text = some (entries.map pair)

def rejects (n : Nat) (text : String) : Prop :=
  ∃ rows : List (Nat × Nat), parse text = some rows ∧
    ∀ s t, (s,t) ∈ rows → Excluded n s t ∧ Excluded n t s

theorem all_parts {n : Nat} (parts : List (Part n)) (text : String)
    (mem : text ∈ parts.map Part.text) : rejects n text := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
  refine ⟨_,p.verified,?_⟩
  intro s t h
  have excluded := excludes_every_row n p.text p.entries p.verified _ p.verified s t h
  exact ⟨excluded,swap _ _ _ excluded⟩

theorem rejects_original {n : Nat} {text : String} (proof : rejects n text)
    (rows : List (Nat × Nat)) (read : parse text = some rows)
    (s t : Nat) (mem : (s,t) ∈ rows) (x y : Golay.Row)
    (hx : Golay.binary n x) (hy : Golay.binary n y)
    (hs : ∀ i, i < n → s.testBit i = decide (x i = y i))
    (ht : ∀ i, i < n → t.testBit i = decide (x i = y (n-1-i))) :
    ¬ Golay.complementary n x y := by
  obtain ⟨r,eq,bad⟩ := proof
  rw [read] at eq
  cases eq
  exact (bad s t mem).1 x y hx hy hs ht

#print axioms all_parts
#print axioms rejects_original
end CheckedSelectorTable
