import GateLines

namespace IrvingLeather.CutLattice
variable {P E : Type*} [PartialOrder E] {uses : P → E → Prop} {z : ℕ}
    {A : Set E}
    (chain : ∀ p x y, uses p x → uses p y → x ≤ y ∨ y ≤ x)
    (total : ∀ e, ∃ p, uses p e)
    (C : ℕ → Cut uses)
    (L : Path (collection uses A) z)
    (matchC : ∀ k, k ≤ z → past (C k) = L.C k)

include chain matchC

theorem progress {p : P} {j k : ℕ} (jk : j ≤ k) (kz : k ≤ z) :
    (C j).pick p ≤ (C k).pick p := by
  apply (subset_past chain _ _).mp _ p
  rw [matchC _ (jk.trans kz),matchC _ kz]
  exact L.mono jk

include total

/-- Any line changed at a step can be used to detect that step. -/
theorem detected (i : Fin z) (p : P) (h : changes C i.val p)
    (D : permitted uses A) :
    i ∈ L.passes (past D.val) ↔ (C (i.val+1)).pick p ≤ D.val.pick p := by
  have step := progress chain C L matchC (p := p) (Nat.le_succ i.val) i.isLt
  have pos := (C (i.val+1)).incident p
  have hi : (C (i.val+1)).pick p ∈ L.C (i.val+1) := by
    rw [← matchC _ i.isLt]
    exact ⟨p,le_rfl⟩
  have lo : (C (i.val+1)).pick p ∉ L.C i.val := by
    rw [← matchC _ i.isLt.le,past_iff chain _ pos]
    exact fun le => h (le_antisymm step le)
  rw [← past_iff chain _ pos]
  exact (L.allOrNone (union_mem chain A) (inter_mem chain total A)
    (show past D.val ∈ collection uses A from ⟨D,rfl⟩) i hi lo).symm

theorem shared_line (i j : Fin z) (lt : i < j) (p : P)
    (a : changes C i.val p) (b : changes C j.val p) : L.prior i j := by
  rintro _ ⟨D,rfl⟩ g
  rw [detected chain total C L matchC i p a D]
  have q := (detected chain total C L matchC j p b D).mp g
  exact (progress chain C L matchC (Nat.succ_le_succ (le_of_lt lt)) j.isLt).trans q

/-- Recover every set closed along each line as the image of a cut.
The path itself consists of cuts with permitted picks. -/
theorem line_surj
    (ok : ∀ k, k ≤ z → ∀ p, (C k).pick p ∈ A)
    (gen : ∀ e f, e < f → Relation.TransGen (along uses) e f)
    (I : Set (Fin z)) (h : lineLower C I) :
    ∃ D : permitted uses A, L.passes (past D.val) = I := by
  obtain ⟨t,ht,spec⟩ := times C I h
  let D : permitted uses A :=
    ⟨⟨fun p => (C (t p)).pick p,fun p => (C (t p)).incident p,
      splice_anti C ht spec chain gen⟩,fun p => ok _ (ht p) p⟩
  refine ⟨D,?_⟩
  ext i
  obtain ⟨p,hp⟩ := total (L.mark i)
  have ch : changes C i.val p := by
    have g := L.after i
    have a := L.before i
    rw [← matchC _ i.isLt, past_iff chain _ hp] at g
    rw [← matchC _ i.isLt.le, past_iff chain _ hp] at a
    exact fun eq => a (g.trans eq.ge)
  rw [detected chain total C L matchC i p ch D,spec p i ch]
  change (C (i.val+1)).pick p ≤ (C (t p)).pick p ↔ i.val < t p
  constructor
  · intro g
    by_contra hh
    have f := g.trans (progress chain C L matchC (le_of_not_gt hh) i.isLt.le)
    exact ch (le_antisymm (progress chain C L matchC (Nat.le_succ i.val) i.isLt) f)
  · exact fun l => progress chain C L matchC l (ht p)

theorem line_lower_iff
    (ok : ∀ k, k ≤ z → ∀ p, (C k).pick p ∈ A)
    (gen : ∀ e f, e < f → Relation.TransGen (along uses) e f)
    (I : Set (Fin z)) :
    Lower A L I ↔ lineLower C I := by
  constructor
  · exact fun h i j lt p a b => h i j (shared_line chain total C L matchC i j lt p a b)
  · intro h
    obtain ⟨D,rfl⟩ := line_surj chain total C L matchC ok gen I h
    exact (passed A L D).property

/-- In particular the permitted cut assignments are in bijection with
all subsets closed along the lines touched by each step. -/
noncomputable def byLines
    (ok : ∀ k, k ≤ z → ∀ p, (C k).pick p ∈ A)
    (gen : ∀ e f, e < f → Relation.TransGen (along uses) e f) :
    permitted uses A ≃ {I : Set (Fin z) // lineLower C I} :=
  (cutEquiv chain total A L).trans
    (Equiv.subtypeEquivRight (line_lower_iff chain total C L matchC ok gen))

#print axioms shared_line
#print axioms line_surj
#print axioms byLines
end IrvingLeather.CutLattice
