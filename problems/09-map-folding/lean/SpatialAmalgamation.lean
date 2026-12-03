import Std

namespace MapFolding.SpatialAmalgamation

-- A common pair never has opposite orders in the two lists.
def Compatible (xs ys : List α) : Prop :=
  ∀ a b : α, [a,b].Sublist xs → [b,a].Sublist ys → False

private theorem before_tail {a b : α} {zs : List α} (hb : b ∈ zs) :
    [a,b].Sublist (a::zs) :=
  (List.singleton_sublist.mpr hb).cons₂ a

theorem amalgamate (xs ys : List α) (nx : xs.Nodup) (ny : ys.Nodup)
    (h : Compatible xs ys) :
    ∃ zs : List α, zs.Nodup ∧ xs.Sublist zs ∧ ys.Sublist zs ∧
      ∀ a, a ∈ zs ↔ a ∈ xs ∨ a ∈ ys := by
  classical
  induction xs generalizing ys with
  | nil => exact ⟨ys, ny, List.nil_sublist _, List.Sublist.refl _, by simp⟩
  | cons a xs outer =>
    obtain ⟨freshA,tailX⟩ := List.nodup_cons.mp nx
    induction ys with
    | nil => exact ⟨_, List.nodup_cons.mpr ⟨freshA,tailX⟩, List.Sublist.refl _, List.nil_sublist _, by simp⟩
    | cons b ys inner =>
      obtain ⟨freshB,tailY⟩ := List.nodup_cons.mp ny
      by_cases eq : a=b
      · subst b
        obtain ⟨w,nw,sx,sy,mw⟩ := outer ys tailX tailY
          (fun i j x y => h i j (x.cons a) (y.cons a))
        refine ⟨a::w,List.nodup_cons.mpr ⟨?_,nw⟩,sx.cons₂ a,sy.cons₂ a,?_⟩
        · intro ha
          exact ((mw a).mp ha).elim freshA freshB
        · intro v
          simp only [List.mem_cons,mw]
          by_cases e : v=a <;> simp [e,or_assoc]
      · by_cases gone : a ∉ b::ys
        · obtain ⟨w,nw,sx,sy,mw⟩ := outer (b::ys) tailX ny
            (fun i j x y => h i j (x.cons a) y)
          refine ⟨a::w,List.nodup_cons.mpr ⟨?_,nw⟩,sx.cons₂ a,sy.cons a,?_⟩
          · intro ha
            exact ((mw a).mp ha).elim freshA gone
          · intro v
            simp only [List.mem_cons,mw]
            simp only [or_assoc, or_left_comm, or_comm, or_self]
        · have across : a ∈ ys := (List.mem_cons.mp (Classical.not_not.mp gone)).resolve_left eq
          have nb : b ∉ a::xs := by
            intro yes
            have inX := (List.mem_cons.mp yes).resolve_left (Ne.symm eq)
            exact h a b (before_tail inX) (before_tail across)
          obtain ⟨w,nw,sx,sy,mw⟩ := inner tailY (fun i j x y => h i j x (y.cons b))
          refine ⟨b::w,List.nodup_cons.mpr ⟨?_,nw⟩,sx.cons b,sy.cons₂ b,?_⟩
          · intro hb
            exact ((mw b).mp hb).elim nb freshB
          · intro v
            simp only [List.mem_cons,mw]
            simp only [or_assoc, or_left_comm, or_comm, or_self]

private theorem pair_or_reverse {a b : α} {xs : List α}
    (ha : a ∈ xs) (hb : b ∈ xs) (ab : a ≠ b) :
    [a,b].Sublist xs ∨ [b,a].Sublist xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    by_cases h : a=x
    · subst x
      exact Or.inl (before_tail ((List.mem_cons.mp hb).resolve_left (Ne.symm ab)))
    by_cases k : b=x
    · subst x
      exact Or.inr (before_tail ((List.mem_cons.mp ha).resolve_left h))
    exact (ih ((List.mem_cons.mp ha).resolve_left h) ((List.mem_cons.mp hb).resolve_left k)).imp
      (fun t => t.cons x) (fun t => t.cons x)

private theorem self_compatible {xs : List α} (nx : xs.Nodup) : Compatible xs xs := by
  intro a b h k
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nx
    cases h with
    | cons _ h =>
      cases k with
      | cons _ k => exact ih tail h k
      | cons₂ _ k => exact fresh (h.subset (by simp))
    | cons₂ _ h =>
      cases k with
      | cons _ k => exact fresh (k.subset (by simp))
      | cons₂ _ k => exact fresh (h.subset (by simp))

/-- To extend an already amalgamated prefix, compatibility with its last bag
suffices if every old vertex of the new bag occurs in the last bag. -/
theorem extend_prefix (old last new : List α) (no : old.Nodup) (nn : new.Nodup)
    (included : last.Sublist old) (adjacent : Compatible last new)
    (shared : ∀ v, v ∈ old → v ∈ new → v ∈ last) :
    ∃ zs : List α, zs.Nodup ∧ old.Sublist zs ∧ new.Sublist zs ∧
      ∀ v, v ∈ zs ↔ v ∈ old ∨ v ∈ new := by
  apply amalgamate old new no nn
  intro a b ab ba
  have different : a ≠ b := by
    intro eq
    subst b
    exact self_compatible no a a ab ab
  have ma := shared a (ab.subset (by simp)) (ba.subset (by simp))
  have mb := shared b (ab.subset (by simp)) (ba.subset (by simp))
  rcases pair_or_reverse ma mb different with forward | backward
  · exact adjacent a b forward ba
  · exact self_compatible no a b ab (backward.trans included)

end MapFolding.SpatialAmalgamation
