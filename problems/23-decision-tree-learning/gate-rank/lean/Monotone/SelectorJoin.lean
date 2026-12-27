import Monotone.SelectorCost

/-! Common refinement of the two control trees. Each continuation
is counted at its own occurrence in the refined tree. -/
namespace CubeTree.Port
open Function Tree Cone Direction

variable {C I J : Type}

def Up (L : Labels C I) :=
  ∀ x y : C → Bool, (∀ j, x j = true → y j = true) →
    ∀ v, answer (L x) v = true → answer (L y) v = true

def closed (S : Set (C → Bool)) :=
  ∀ x ∈ S, ∀ y ∈ S, (fun j => x j && y j) ∈ S

theorem down {S : Set (C → Bool)} (h : closed S) (j : C) (b : Bool) :
    closed (region S j b) := by
  intro x hx y hy
  refine ⟨h x hx.1 y hy.1, ?_⟩
  simp [hx.2,hy.2]

theorem ordered {L : Labels C I} (up : Up L)
    {x y : C → Bool} (le : ∀ j, x j = true → y j = true)
    {i j : I} (a : L x = .inr i) (b : L y = .inr j) : j = i := by
  classical
  have e := up x y le (fun u => decide (u = i)) (by simp [a,answer])
  simpa [b,answer] using e

inductive Names (L : Labels C I) (w : I → ℕ) : Set (C → Bool) → ℕ → Prop where
| bit {S : Set (C → Bool)} {k : ℕ} (z : Bool)
    (ok : ∀ x ∈ S, L x = .inl z) : Names L w S k
| slot {S : Set (C → Bool)} {k : ℕ} (i : I)
    (ok : ∀ x ∈ S, L x = .inr i) (paid : w i ≤ k) : Names L w S k
| test {S : Set (C → Bool)} {k l r : ℕ} (j : C)
    (left : Names L w (region S j false) l)
    (right : Names L w (region S j true) r)
    (cap : l + r ≤ k) : Names L w S k

theorem fixed_label {L : Labels C I} (up : Up L) {S : Set (C → Bool)} (h : closed S)
    (f : ∀ x ∈ S, answer (L x) (fun _ => false) = false)
    (g : ∀ x ∈ S, answer (L x) (fun _ => true) = true)
    {x i} (hx : x ∈ S) (hi : L x = .inr i) :
    ∀ y ∈ S, L y = .inr i := by
  have active (y) (hy : y ∈ S) : ∃ j, L y = .inr j := by
    cases p : L y with
    | inr j => exact ⟨j,rfl⟩
    | inl c =>
      have a : c = false := by simpa [answer,p] using f y hy
      have b : c = true := by simpa [answer,p] using g y hy
      exact (Bool.false_ne_true (a.symm.trans b)).elim
  intro y hy
  obtain ⟨j,hj⟩ := active y hy
  obtain ⟨k,hk⟩ := active _ (h x hx y hy)
  have u := ordered up (fun t e => (show x t = true ∧ y t = true by simpa using e).1) hk hi
  have v := ordered up (fun t e => (show x t = true ∧ y t = true by simpa using e).2) hk hj
  exact hj.trans (congrArg Sum.inr (v.trans u.symm))

theorem one_name {L : Labels C I} (up : Up L) {S : Set (C → Bool)} (h : closed S)
    {a b : Bool} (f : ∀ x ∈ S, answer (L x) (fun _ => false) = a)
    (g : ∀ x ∈ S, answer (L x) (fun _ => true) = b)
    {k : ℕ} {w : I → ℕ} (pay : ∀ x ∈ S, ∀ i, L x = .inr i → w i ≤ k) :
    Names L w S k := by
  by_cases fa : a = true
  · refine .bit true fun x hx => ?_
    have e := (f x hx).trans fa
    cases p : L x with
    | inl v => exact congrArg Sum.inl (show v = _ by simpa [p,answer] using e)
    | inr i => simp [p,answer] at e
  by_cases fb : b = false
  · refine .bit false fun x hx => ?_
    have e := (g x hx).trans fb
    cases p : L x with
    | inl v => exact congrArg Sum.inl (show v = _ by simpa [p,answer] using e)
    | inr i => simp [p,answer] at e
  have live (x) (hx : x ∈ S) : ∃ i, L x = .inr i := by
    cases p : L x with
    | inr i => exact ⟨i,rfl⟩
    | inl c =>
      have e : c = a := by simpa [answer,p] using f x hx
      have d : c = b := by simpa [answer,p] using g x hx
      cases c
      · exact (fb d.symm).elim
      · exact (fa e.symm).elim
  by_cases present : S.Nonempty
  · obtain ⟨x,hx⟩ := present
    obtain ⟨i,hi⟩ := live x hx
    refine .slot i ?_ (pay x hx i hi)
    have a0 : a = false := by cases a <;> first | rfl | exact (fa rfl).elim
    have b1 : b = true := by cases b <;> first | rfl | exact (fb rfl).elim
    exact fixed_label up h (fun v hv => (f v hv).trans a0)
      (fun v hv => (g v hv).trans b1) hx hi
  · exact .bit false fun x hx => (present ⟨x,hx⟩).elim

theorem refine_one {L : Labels C I} (up : Up L) {w v : I → ℕ}
    {S U V : Set (C → Bool)} {a : Bool} {k d : ℕ}
    (f : ∀ x ∈ U, answer (L x) (fun _ => false) = a)
    (pay : ∀ x ∈ U, ∀ i, L x = .inr i → w i ≤ k)
    (other : Cover true L v V d) (h : closed S) (lo : S ⊆ U) (hi : S ⊆ V) :
    Names L (fun i => w i * v i) S (k*d) := by
  induction other generalizing S with
  | finish b g _ cost =>
    exact one_name up h (fun x hx => f x (lo hx)) (fun x hx => g x (hi hx))
      fun x hx i e => Nat.mul_le_mul (pay x (lo hx) i e) (cost x (hi hx) i e)
  | test j _ _ lim left right =>
    refine .test j (left (down h j false) (fun _ hx => lo hx.1)
      (fun _ hx => ⟨hi hx.1,hx.2⟩)) (right (down h j true)
      (fun _ hx => lo hx.1) (fun _ hx => ⟨hi hx.1,hx.2⟩)) ?_
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ lim

theorem refine_both {L : Labels C I} (up : Up L) {w v : I → ℕ}
    {S U V : Set (C → Bool)} {k d : ℕ}
    (first : Cover false L w U k) (other : Cover true L v V d)
    (h : closed S) (lo : S ⊆ U) (hi : S ⊆ V) :
    Names L (fun i => w i * v i) S (k*d) := by
  induction first generalizing S with
  | finish a f _ pay => exact refine_one up f pay other h lo hi
  | test j _ _ lim left right =>
    refine .test j (left (down h j false) (fun _ hx => ⟨lo hx.1,hx.2⟩)
      (fun _ hx => hi hx.1)) (right (down h j true)
      (fun _ hx => ⟨lo hx.1,hx.2⟩) (fun _ hx => hi hx.1)) ?_
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ lim

theorem continuations [DecidableEq I] {L : Labels C I} (up : Up L)
    {F : I → Partial J} (fit : ∀ i, Slot.fits (F i)) (live : ∀ i b, has (F i) b)
    (u v : Tree (C ⊕ (I × J))) (lo : compare L Set.univ F u)
    (hi : compare L Set.univ F v) :
    Names L (fun i => price false (F i) * price true (F i)) Set.univ
      (Direction.count false u * Direction.count true v) :=
  refine_both up (simulate false u lo fit (fun i => live i false))
    (simulate true v hi fit (fun i => live i true))
    (fun _ _ _ _ => Set.mem_univ _) (fun _ h => h) (fun _ h => h)

end CubeTree.Port
