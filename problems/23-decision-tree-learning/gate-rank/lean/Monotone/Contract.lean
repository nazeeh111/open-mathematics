import Monotone.Reach

/-! Local contraction with partial examples. A mismatch on one row,
together with the two corners, suffices for the closure search. -/

namespace CubeTree.Sections
open scoped Classical
noncomputable section
variable {I J K : Type} {s : Tables I J}

def columns (s : Tables I J) (pick : K → J) : Tables I K :=
  fun c k => s c (pick k)

lemma select_increasing (inc : Increasing s) (pick : K → J) :
    Increasing (columns s pick) := fun x y le k => inc x y le (pick k)

lemma select_block {U : Set I} (h : Block s U) (pick : K → J) :
    Block (columns s pick) U := by
  obtain ⟨g,t,gu,ok⟩ := h
  exact ⟨g,columns t pick,gu,fun x y k => ok x y (pick k)⟩

def rows (a : Bool → J) (z : J) : Option Bool → J
| none => z
| some b => a b

lemma different {c d : Cube I} (inc : Increasing s) [Fintype I]
    (a : Bool → J) (hc : ∀ b, s c (a b) = b) (hd : ∀ b, s d (a b) = b)
    (z : J) (ne : s c z ≠ s d z) :
    ∃ i, forced (columns s (rows a z)) i ∧ forced s i := by
  let t := columns s (rows a z)
  have ax : Active (t c) := fun b => ⟨some b,hc b⟩
  have ay : Active (t d) := fun b => ⟨some b,hd b⟩
  have neq : t c ≠ t d := fun he => ne (congrFun he none)
  obtain ⟨i,h⟩ := closure (select_increasing inc (rows a z)) ax ay neq
  exact ⟨i,h,fun _ hu => h _ (select_block hu _)⟩

def encode (H : J → Bool) (x : Cube I × J) : Cube I × Bool := (x.1,H x.2)
def contract (s : Tables I J) (rep : Bool → J) : Tables I Bool :=
  fun c b => s c (rep b)

def Good (s : Tables I J) (H : J → Bool) (rep : Bool → J) (c : Cube I) (z : J) :=
  Active (s c) → H z = s c z ∧ s c (rep (s c z)) = s c z

lemma inactive {f : J → Bool} (h : ¬Active f) (x y : J) : f x = f y := by
  apply Classical.byContradiction
  intro neq
  apply h
  intro b
  by_cases e : f x = b
  · exact ⟨x,e⟩
  refine ⟨y,?_⟩
  cases fx : f x <;> cases fy : f y <;> cases b <;> simp_all

theorem preserve {H : J → Bool} {rep : Bool → J} {c : Cube I} {z : J}
    (h : Good s H rep c z) : contract s rep c (H z) = s c z := by
  by_cases active : Active (s c)
  · obtain ⟨e,p⟩ := h active
    rw [e]
    exact p
  · exact inactive active _ _

theorem backward {H : J → Bool} {rep : Bool → J} (xs : List (Cube I × J))
    (kept : ∀ x ∈ xs, Good s H rep x.1 x.2)
    (g : Tables I Bool)
    (smaller : ∀ x ∈ xs.map (encode H), g x.1 x.2 = contract s rep x.1 x.2) :
    ∀ x ∈ xs, g x.1 (H x.2) = s x.1 x.2 := by
  intro x hx
  have e := smaller _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
  exact e.trans (preserve (kept x hx))

/-- Failing either test gives an actual disagreement, even though the
representatives can be far from the original example. -/
theorem refine_or_keep [Fintype I] (inc : Increasing s) (c d : Cube I)
    (a rep : Bool → J) (hc : ∀ b, s c (a b) = b)
    (hd : Active (s d) → ∀ b, s d (a b) = b)
    (hr : ∀ b, s c (rep b) = b) (z : J) :
    Good s (s c) rep d z ∨
      ∃ y, (y = z ∨ y = rep (s d z)) ∧ s c y ≠ s d y ∧
        ∃ i, forced (columns s (rows a y)) i ∧ forced s i := by
  by_cases act : Active (s d)
  · by_cases eq : s c z = s d z
    · by_cases second : s d (rep (s d z)) = s d z
      · exact Or.inl (fun _ => ⟨eq,second⟩)
      · have ne : s c (rep (s d z)) ≠ s d (rep (s d z)) := by
          rw [hr]; exact Ne.symm second
        exact Or.inr ⟨_,.inr rfl,ne,different inc a hc (hd act) _ ne⟩
    · exact Or.inr ⟨_,.inl rfl,eq,different inc a hc (hd act) _ eq⟩
  · exact Or.inl (fun h => (act h).elim)

end
end CubeTree.Sections
