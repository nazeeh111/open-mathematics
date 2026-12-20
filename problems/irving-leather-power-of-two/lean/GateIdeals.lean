import CutFamily
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-! A saturated chain in a family of sets closed under union and
intersection. No assumption on the underlying exchange histories is
needed. The order on steps here is defined by implication. -/

namespace IrvingLeather.CutLattice

structure Path {E : Type*} (F : Set (Set E)) (z : ℕ) where
  C : ℕ → Set E
  mem : ∀ i, i ≤ z → C i ∈ F
  mono : Monotone C
  bottom : ∀ X ∈ F, C 0 ⊆ X
  top : ∀ X ∈ F, X ⊆ C z
  mark : Fin z → E
  after : ∀ i, mark i ∈ C (i.val+1)
  before : ∀ i, mark i ∉ C i.val
  sat : ∀ i : Fin z, ∀ X ∈ F, C i.val ⊆ X → X ⊆ C (i.val+1) →
    X = C i.val ∨ X = C (i.val+1)

namespace Path
variable {E : Type*} {F : Set (Set E)} {z : ℕ} (L : Path F z)

def passes (X : Set E) : Set (Fin z) := {i | L.mark i ∈ X}

def prior (i j : Fin z) : Prop :=
  ∀ X ∈ F, j ∈ L.passes X → i ∈ L.passes X

theorem prior_index {i j : Fin z} (h : L.prior i j) : i ≤ j := by
  by_contra hg
  have hs : j.val + 1 ≤ i.val := Nat.succ_le_of_lt (lt_of_not_ge hg)
  exact L.before i (L.mono hs (h _ (L.mem _ j.isLt) (L.after j)))

def stepOrder : PartialOrder (Fin z) where
  le := L.prior
  lt i j := L.prior i j ∧ ¬ L.prior j i
  lt_iff_le_not_le _ _ := Iff.rfl
  le_refl _ _ _ h := h
  le_trans _ _ _ h k X f g := h X f (k X f g)
  le_antisymm _ _ h k := le_antisymm (L.prior_index h) (L.prior_index k)

variable (uh : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F)
variable (ih : ∀ X ∈ F, ∀ Y ∈ F, X ∩ Y ∈ F)
include uh ih

/-- All the new elements of a step have exactly the same membership
pattern as its chosen element. -/
theorem allOrNone {X : Set E} (hX : X ∈ F) (i : Fin z) {e : E}
    (h : e ∈ L.C (i.val + 1)) (g : e ∉ L.C i.val) :
    e ∈ X ↔ i ∈ L.passes X := by
  let Y := (X ∪ L.C i.val) ∩ L.C (i.val + 1)
  have hy : Y ∈ F := ih _ (uh _ hX _ (L.mem _ i.isLt.le)) _ (L.mem _ i.isLt)
  have lo : L.C i.val ⊆ Y :=
    fun _ f => ⟨Or.inr f, L.mono (Nat.le_succ _) f⟩
  have hi : Y ⊆ L.C (i.val + 1) := fun _ f => f.2
  change e ∈ X ↔ L.mark i ∈ X
  rcases L.sat i Y hy lo hi with eq | eq
  · exact ⟨fun he => (g (eq ▸ (show e ∈ Y from ⟨Or.inl he,h⟩))).elim,
      fun hm => (L.before i (eq ▸ (show L.mark i ∈ Y from ⟨Or.inl hm,L.after i⟩))).elim⟩
  · have ma : L.mark i ∈ Y := eq.symm ▸ L.after i
    have ea : e ∈ Y := eq.symm ▸ h
    exact ⟨fun _ => ma.1.resolve_right (L.before i), fun _ => ea.1.resolve_right g⟩

theorem reflects {X Y : Set E} (hX : X ∈ F) (hY : Y ∈ F)
    (a : L.passes X ⊆ L.passes Y) : X ⊆ Y := by
  have aux : ∀ k, k ≤ z → ∀ e ∈ L.C k, e ∈ X → e ∈ Y := by
    intro k
    induction k with
    | zero => exact fun _ _ h _ => L.bottom _ hY h
    | succ k ind =>
      intro hk e he hx
      by_cases g : e ∈ L.C k
      · exact ind (Nat.le_of_succ_le hk) e g hx
      · let i : Fin z := ⟨k, hk⟩
        exact (L.allOrNone uh ih hY i he g).mpr (a ((L.allOrNone uh ih hX i he g).mp hx))
  exact fun e he => aux _ le_rfl e (L.top _ hX he) he

theorem passes_inj {X Y : Set E} (hX : X ∈ F) (hY : Y ∈ F)
    (a : L.passes X = L.passes Y) : X = Y :=
  Set.Subset.antisymm (L.reflects uh ih hX hY a.le) (L.reflects uh ih hY hX a.ge)

omit uh in
theorem principal (i : Fin z) :
    ∃ X ∈ F, ∀ j, j ∈ L.passes X ↔ L.prior j i := by
  classical
  suffices aux : ∀ s : Finset (Fin z), ∃ X ∈ F, i ∈ L.passes X ∧
      ∀ j ∈ s, j ∈ L.passes X → L.prior j i by
    obtain ⟨X,hX,hi,h⟩ := aux Finset.univ
    exact ⟨X,hX,fun j => ⟨h j (Finset.mem_univ _),fun g => g X hX hi⟩⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_,L.mem _ i.isLt,L.after i,by simp⟩
  | @insert j s _ ind =>
    obtain ⟨X,hX,hi,h⟩ := ind
    by_cases p : L.prior j i
    · refine ⟨X,hX,hi,fun k hk g => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl|hm
      · exact p
      · exact h _ hm g
    · unfold prior at p
      push_neg at p
      obtain ⟨Y,hY,f,g⟩ := p
      refine ⟨X ∩ Y,ih _ hX _ hY,⟨hi,f⟩,fun k hk m => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl|hm
      · exact (g m.2).elim
      · exact h _ hm m.1

theorem passes_iff (I : Set (Fin z)) :
    (∃ X ∈ F, L.passes X = I) ↔ ∀ i j, L.prior i j → j ∈ I → i ∈ I := by
  classical
  constructor
  · rintro ⟨X,hX,rfl⟩ i j g
    exact g X hX
  intro down
  suffices aux : ∀ s : Finset (Fin z), ∃ X ∈ F,
      L.passes X ⊆ I ∧ ∀ j ∈ s, j ∈ I → j ∈ L.passes X by
    obtain ⟨X,hX,sub,h⟩ := aux Finset.univ
    exact ⟨X,hX,Set.Subset.antisymm sub fun j hj => h _ (Finset.mem_univ j) hj⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨L.C 0,L.mem _ (Nat.zero_le z),fun i hi => ?_,by simp⟩
    exact (L.before i (L.mono (Nat.zero_le _) hi)).elim
  | @insert j s _ ind =>
    obtain ⟨X,hX,sub,h⟩ := ind
    by_cases a : j ∈ I
    · obtain ⟨Y,hY,b⟩ := L.principal ih j
      refine ⟨X ∪ Y,uh _ hX _ hY,?_,?_⟩
      · rintro k (g|g)
        · exact sub g
        · exact down k j ((b k).mp g) a
      · intro k hk g
        rcases Finset.mem_insert.mp hk with rfl|hm
        · exact Or.inr ((b _).mpr fun _ _ x => x)
        · exact Or.inl (h k hm g)
    · refine ⟨X,hX,sub,fun k hk g => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl|hm
      · contradiction
      · exact h k hm g

#print axioms stepOrder
#print axioms allOrNone
#print axioms passes_inj
#print axioms passes_iff

end Path
end IrvingLeather.CutLattice
