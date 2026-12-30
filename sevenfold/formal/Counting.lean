import Std

/-! A finite cover by a list. An element of the list need not satisfy P.
    This file and the counting proof require only the Lean standard library. -/
namespace Nets

def Few {α : Type} (n : Nat) (P : α → Prop) : Prop :=
  ∃ l : List α, l.length ≤ n ∧ ∀ x, P x → x ∈ l

variable {α β : Type} {n m : Nat} {P Q : α → Prop} {I : β → Prop}

theorem Few.mono (h : Few n P) (k : n ≤ m) (sub : ∀ x, Q x → P x) :
    Few m Q := by
  obtain ⟨l,hl,w⟩ := h
  exact ⟨l, Nat.le_trans hl k, fun x hx => w x (sub x hx)⟩

theorem Few.empty (h : ∀ x, ¬P x) : Few n P :=
  ⟨[], Nat.zero_le _, fun x hx => (h x hx).elim⟩

theorem Few.unique (h : ∀ x y, P x → P y → x = y) : Few 1 P := by
  classical
  by_cases ex : ∃ x, P x
  · obtain ⟨x,hx⟩ := ex
    exact ⟨[x],by simp,by intro y hy; rw [h y x hy hx]; simp⟩
  · exact Few.empty (fun x hx => ex ⟨x,hx⟩)

theorem Few.union (hp : Few n P) (hq : Few m Q) : Few (n+m) (fun x => P x ∨ Q x) := by
  obtain ⟨l,hl,w⟩ := hp
  obtain ⟨r,hr,v⟩ := hq
  refine ⟨l++r,by simp only [List.length_append]; omega, ?_⟩
  intro x h
  exact List.mem_append.mpr (Or.imp (w x) (v x) h)

/-- The index list can be an overestimate. Empty fibers cost nothing. -/
theorem Few.byList (l : List β) (R : α → β → Prop)
    (cover : ∀ x, P x → ∃ i ∈ l, R x i)
    (fiber : ∀ i, Few m (fun x => P x ∧ R x i)) :
    Few (l.length*m) P := by
  induction l generalizing P with
  | nil =>
    apply Few.empty
    intro x hx
    simpa using cover x hx
  | cons a l ih =>
    let U := fun x => P x ∧ ∃ i ∈ l, R x i
    have tail : Few (l.length*m) U := by
      apply ih
      · exact fun _ h => h.2
      · intro b
        exact (fiber b).mono (by omega) fun _ h => ⟨h.1.1,h.2⟩
    apply (tail.union (fiber a)).mono (by simp [Nat.succ_mul])
    intro x hx
    obtain ⟨i,hi,hr⟩ := cover x hx
    rcases List.mem_cons.mp hi with rfl|hi
    · exact Or.inr ⟨hx,hr⟩
    · exact Or.inl ⟨hx,i,hi,hr⟩

theorem Few.byCover (hi : Few n I) (R : α → β → Prop)
    (cover : ∀ x, P x → ∃ i, I i ∧ R x i)
    (fiber : ∀ i, I i → Few m (fun x => P x ∧ R x i)) :
    Few (n*m) P := by
  classical
  obtain ⟨l,hl,f⟩ := hi
  have h : Few (l.length*m) P := by
    apply Few.byList l (fun x i => I i ∧ R x i)
    · intro x hx
      obtain ⟨i,hi,r⟩ := cover x hx
      exact ⟨i,f i hi,hi,r⟩
    · intro i
      by_cases z : I i
      · exact (fiber i z).mono (by omega) fun _ h => ⟨h.1,h.2.2⟩
      · exact Few.empty (fun _ h => z h.2.1)
  exact h.mono (Nat.mul_le_mul_right _ hl) (fun _ p => p)

theorem Few.image (hi : Few n I) (f : β → α)
    (cover : ∀ x, P x → ∃ i, I i ∧ f i = x) : Few n P := by
  obtain ⟨l,hl,w⟩ := hi
  refine ⟨l.map f,by simpa using hl,?_⟩
  intro x hx
  obtain ⟨i,hi,hf⟩ := cover x hx
  exact List.mem_map.mpr ⟨i,w i hi,hf⟩

theorem Few.range (n : Nat) : Few n (fun x : Nat => x < n) :=
  ⟨List.range n, by simp, fun _ h => List.mem_range.mpr h⟩

theorem min_exists (P : α → Prop) (f : α → Nat) (hx : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  classical
  suffices h : ∀ n, ∀ x, P x → f x = n → ∃ x, P x ∧ ∀ y, P y → f x ≤ f y by
    obtain ⟨x,hx⟩ := hx
    exact h _ x hx rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x hx he
    by_cases good : ∀ y, P y → f x ≤ f y
    · exact ⟨x,hx,good⟩
    · obtain ⟨y,hy⟩ := Classical.not_forall.mp good
      have py := Classical.byContradiction (fun t : ¬ P y => hy (fun u => (t u).elim))
      have lt : f y < n := by have h := fun a => hy (fun _ => a); omega
      exact ih _ lt y py rfl

end Nets
