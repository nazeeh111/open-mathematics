import Std

namespace ForestSwitch

/-- The two input cycles are oriented and rotated so the edge cut in each
is the closing edge from its last vertex to its first. -/
def joined {α : Type} {m n : Nat} (a : Fin m → α) (b : Fin n → α)
    (i : Fin (m+n)) : α :=
  if h : i.val < m then a ⟨i.val,h⟩ else b ⟨i.val-m, by have := i.isLt; omega⟩

def step {α : Type} {n : Nat} (p : Fin n → α) (x y : α) : Prop :=
  ∃ i j, i.val+1 = j.val ∧ p i = x ∧ p j = y

def cycleEdge {α : Type} {n : Nat} (p : Fin n → α) (hn : 0 < n) (x y : α) : Prop :=
  step p x y ∨ (p ⟨n-1,by omega⟩ = x ∧ p ⟨0,hn⟩ = y)

private def left {m : Nat} (n : Nat) (i : Fin m) : Fin (m+n) := ⟨i.val,by have := i.isLt; omega⟩
private def right (m : Nat) {n : Nat} (j : Fin n) : Fin (m+n) := ⟨m+j.val,by have := j.isLt; omega⟩

@[simp] private theorem joined_left {α} {m n} (a : Fin m → α) (b : Fin n → α) (i : Fin m) :
    joined a b (left n i) = a i := by simp [joined, left, i.isLt]

@[simp] private theorem joined_right {α} {m n} (a : Fin m → α) (b : Fin n → α) (j : Fin n) :
    joined a b (right m j) = b j := by
  simp [joined, right, show ¬ m+j.val < m by omega]
  congr 1
  apply Fin.ext
  simp
  omega

theorem unique {α} {m n} {a : Fin m → α} {b : Fin n → α}
    (ha : ∀ i j, a i = a j → i = j) (hb : ∀ i j, b i = b j → i = j)
    (separate : ∀ i j, a i ≠ b j) :
    ∀ i j, joined a b i = joined a b j → i = j := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  unfold joined at h
  split at h <;> split at h
  · exact Fin.ext (congrArg (fun k : Fin m => k.val) (ha _ _ h))
  · exact False.elim (separate _ _ h)
  · exact False.elim (separate _ _ h.symm)
  · have h' := congrArg Fin.val (hb _ _ h)
    apply Fin.ext
    simp at h'
    omega

theorem coverage {α} {m n} (a : Fin m → α) (b : Fin n → α) (x : α) :
    (∃ i, joined a b i = x) ↔ (∃ i, a i = x) ∨ (∃ j, b j = x) := by
  constructor
  · rintro ⟨i,h⟩
    unfold joined at h
    split at h
    · exact Or.inl ⟨_,h⟩
    · exact Or.inr ⟨_,h⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨left n i, joined_left a b i⟩
    · exact ⟨right m j, joined_right a b j⟩

theorem edges {α} {m n} (a : Fin m → α) (b : Fin n → α)
    (hm : 0 < m) (hn : 0 < n) (x y : α) :
    cycleEdge (joined a b) (by omega) x y ↔
      step a x y ∨ step b x y ∨
      (a ⟨m-1,by omega⟩ = x ∧ b ⟨0,hn⟩ = y) ∨
      (b ⟨n-1,by omega⟩ = x ∧ a ⟨0,hm⟩ = y) := by
  have last : (⟨m+n-1, by omega⟩ : Fin (m+n)) = right m (⟨n-1,by omega⟩ : Fin n) := by
    apply Fin.ext
    simp [right]
    omega
  have first : (⟨0, by omega⟩ : Fin (m+n)) = left n (⟨0,hm⟩ : Fin m) := rfl
  unfold cycleEdge
  rw [last,first,joined_right,joined_left]
  constructor
  · rintro (⟨i,j,s,h,k⟩ | wrap)
    · have hi := i.isLt
      have hj := j.isLt
      unfold joined at h k
      split at h <;> split at k
      · exact Or.inl ⟨_,_,s,h,k⟩
      · have ei : i.val = m-1 := by omega
        have ej : j.val-m = 0 := by omega
        exact Or.inr (Or.inr (Or.inl ⟨by simpa only [ei] using h, by simpa only [ej] using k⟩))
      · omega
      · exact Or.inr (Or.inl ⟨_,_,by simp; omega,h,k⟩)
    · exact Or.inr (Or.inr (Or.inr wrap))
  · rintro (⟨i,j,s,h,k⟩ | ⟨i,j,s,h,k⟩ | ⟨h,k⟩ | wrap)
    · exact Or.inl ⟨left n i,left n j,s,by simpa using h,by simpa using k⟩
    · exact Or.inl ⟨right m i,right m j,by simp [right]; omega,by simpa using h,by simpa using k⟩
    · exact Or.inl ⟨left n ⟨m-1,by omega⟩,right m ⟨0,hn⟩,by simp [left,right]; omega,
                      by simpa using h,by simpa using k⟩
    · exact Or.inr wrap

#print axioms unique
#print axioms coverage
#print axioms edges

end ForestSwitch
