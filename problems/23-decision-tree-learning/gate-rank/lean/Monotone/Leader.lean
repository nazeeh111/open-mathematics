import Monotone.Lifts

/-! Minimal hitting sets along negative traces. In a one-child we
may discard every redundant residual edge as long as the two
inclusions of Below hold. In a zero-child the pivot has its own
private edge, even after continuing down the tree. -/
namespace CubeTree.Leader

variable {I : Type}

def Hits (G : Set (Set I)) (H : Set I) : Prop :=
  ∀ e ∈ G, ∃ i ∈ H, i ∈ e

def PrivateRows (G : Set (Set I)) (H : Set I) : Prop :=
  ∀ i ∈ H, ∃ e ∈ G, i ∈ e ∧ ∀ j ∈ H, j ∈ e → j = i

def Below (i : I) (G K : Set (Set I)) : Prop :=
  (∀ e ∈ G, ∃ f ∈ K, f ⊆ e \ {i}) ∧
  (∀ f ∈ K, ∃ e ∈ G, f = e \ {i})

def Leads (i : I) (G : Set (Set I)) : Prop :=
  ∃ e ∈ G, i ∈ e ∧ ∀ f ∈ G, ∀ j ∈ e, j ∈ f → i ∈ f

inductive Trace : Set (Set I) → Set I → Prop where
| done : Trace ∅ ∅
| one {G K : Set (Set I)} {Q : Set I} (i : I) :
    Below i G K → Trace K Q → Trace G Q
| zero {G : Set (Set I)} {Q : Set I} (i : I) :
    Leads i G → Trace {e | e ∈ G ∧ i ∉ e} Q → Trace G (insert i Q)

theorem private_hit {G : Set (Set I)} {H : Set I} (h : Trace G H) :
    Hits G H ∧ PrivateRows G H := by
  induction h with
  | done => simp [Hits,PrivateRows]
  | @one g k q i below sub ih =>
    have avoid : ∀ a ∈ q, a ≠ i := by
      intro a ha
      obtain ⟨f,hf,af,_⟩ := ih.2 a ha
      obtain ⟨e,_,rfl⟩ := below.2 f hf
      exact af.2
    constructor
    · intro e he
      obtain ⟨f,hf,le⟩ := below.1 e he
      obtain ⟨a,ha,af⟩ := ih.1 f hf
      exact ⟨a,ha,(le af).1⟩
    · intro a ha
      obtain ⟨f,hf,af,unique⟩ := ih.2 a ha
      obtain ⟨e,he,rfl⟩ := below.2 f hf
      exact ⟨e,he,af.1,fun j hj je => unique j hj ⟨je,avoid j hj⟩⟩
  | @zero g q i lead sub ih =>
    obtain ⟨e,he,ie,leader⟩ := lead
    constructor
    · intro f hf
      by_cases h : i ∈ f
      · exact ⟨i,Set.mem_insert _ _,h⟩
      obtain ⟨a,ha,af⟩ := ih.1 f ⟨hf,h⟩
      exact ⟨a,Set.mem_insert_of_mem _ ha,af⟩
    · intro a ha
      rcases Set.mem_insert_iff.mp ha with eq|ha
      · subst a
        refine ⟨e,he,ie,?_⟩
        intro j hj je
        rcases Set.mem_insert_iff.mp hj with rfl|hj
        · rfl
        obtain ⟨f,hf,jf,_⟩ := ih.2 j hj
        exact False.elim (hf.2 (leader f hf.1 j je jf))
      · obtain ⟨f,hf,af,unique⟩ := ih.2 a ha
        refine ⟨f,hf.1,af,?_⟩
        intro j hj jf
        rcases Set.mem_insert_iff.mp hj with rfl|hj
        · exact False.elim (hf.2 jf)
        · exact unique j hj jf

theorem minimal {G : Set (Set I)} {H B : Set I} (h : Trace G H) (sub : B ⊆ H)
    (hits : Hits G B) : H ⊆ B := by
  intro i hi
  obtain ⟨e,he,_,uniq⟩ := (private_hit h).2 i hi
  obtain ⟨j,hj,je⟩ := hits e he
  exact (uniq j (sub hj) je) ▸ hj

end CubeTree.Leader

namespace CubeTree.Tree

variable {I : Type}

theorem path_of_agreement (t : Tree I) (a b : I → Bool) (h : ∀ i, reads a i t → a i = b i) :
    t.address a = t.address b := by
  induction t with
  | leaf => rfl
  | ask i l r left right =>
    have e := h i (by rw [reads]; exact Or.inl rfl)
    rw [address,address,← e]
    split
    · rename_i hi
      exact congrArg (fun v => l.leaves + v)
        (right fun j hj => h j (by rw [reads,hi]; exact Or.inr hj))
    · rename_i hi
      apply left
      intro j hj
      exact h j (by rw [reads,if_neg hi]; exact Or.inr hj)

/-- A path is determined by its set of probed zeros, allowing even
repeated bit tests. -/
theorem zero_leaf (t : Tree I) (x y : I → Bool)
    (same : ∀ i, (t.reads x i ∧ x i = false) ↔ (t.reads y i ∧ y i = false)) :
    t.address x = t.address y := by
  classical
  let z : I → Bool := fun i => if reads x i t ∧ x i = false then false else true
  have first : t.address x = t.address z := by
    apply path_of_agreement
    intro i hi
    simp [z,hi]
  have second : t.address y = t.address z := by
    apply path_of_agreement
    intro i hi
    unfold z
    split
    · rename_i h
      exact ((same i).mp h).2
    · rename_i h
      cases v : y i
      · exact False.elim (h ((same i).mpr ⟨hi,v⟩))
      · rfl
  exact first.trans second.symm

end CubeTree.Tree
