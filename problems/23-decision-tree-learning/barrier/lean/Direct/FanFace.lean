import Direct.FanCorners

/-! A finite set of values probing the pure inputs of a threshold gate. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fan
set_option maxHeartbeats 265000

abbrev poles : Pole := (tip,1-tip)

def inZ (x : ℂ) : Prop := x = 0 ∨ x = 1 ∨ x = tip ∨ x = 1-tip

theorem finite_safe {x : ℂ} (h : inZ x) : safe x := by
  rcases h with rfl|rfl|rfl|rfl
  · exact safe_zero
  · exact safe_one
  · exact tip_safe
  exact safe_flip tip_safe

def cube (s a : ℕ) (ys : List ℂ) : Prop :=
  ys.length = s ∧ ∃ front ending, ys = front ++ ending ∧ ending.length ≤ a ∧
    (∀ x ∈ front, inZ x) ∧ (∀ x ∈ ending, x = tip^2)

/-- Each side projects to one bit. The last a sides, being conjunctions
of at least two bits, can attain the extra value tip squared. -/
def envelope (s a c k : ℕ) (B : ℝ) : Prop :=
  if c = 0 then
    ∀ x y, cube s a x → cube s a y → ‖pass k x - pass k y‖ ≤ 2 * B
  else ∀ x, cube s a x → ‖gap c k x‖ ≤ B

theorem scalar {s a : ℕ} {ys : List ℂ} (len : ys.length = s)
    (good : ∀ x ∈ ys, inZ x) : cube s a ys :=
  ⟨len,ys,[],by simp,by simp,good,by simp⟩

theorem head_test (m n a : ℕ) (xs : List ℂ) (h : corner (List.replicate m poles) xs) :
    cube (m+n) a (xs ++ List.replicate n 0) := by
  have e : ∀ ps : List Pole, ∀ l, corner ps l → (∀ p ∈ ps, p = poles) →
      l.length = ps.length ∧ ∀ x ∈ l, inZ x := by
    intro ps l u
    induction u with
    | nil => simp
    | @lo p ps xs _ ih =>
      intro all
      have eq := all p List.mem_cons_self
      have q := ih (fun t ht => all t (List.mem_cons_of_mem _ ht))
      subst p
      refine ⟨by simp only [List.length_cons,q.1],?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|mem
      · simp [inZ,poles]
      exact q.2 _ mem
    | @hi p ps xs _ ih =>
      intro all
      have eq := all p List.mem_cons_self
      have q := ih (fun t ht => all t (List.mem_cons_of_mem _ ht))
      subst p
      refine ⟨by simp only [List.length_cons,q.1],?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|mem
      · simp [inZ,poles]
      exact q.2 _ mem
  obtain ⟨len,z⟩ := e _ _ h (fun p hp => (List.mem_replicate.mp hp).2)
  apply scalar
  · simp [len]
  intro x hx
  obtain y|y := List.mem_append.mp hx
  · exact z x y
  rw [(List.mem_replicate.mp y).2]
  exact .inl rfl

theorem vol_square (m : ℕ) :
    (volume (List.replicate m poles))^2 = (3/4:ℝ)^m := by
  induction m with
  | zero => simp [volume]
  | succ m ih =>
    rw [List.replicate_succ,volume,mul_pow,div_pow,ih]
    change ‖tip - (1-tip)‖ ^ 2 / 2 ^ 2 * _ = _
    rw [tip_gap,pow_succ]
    ring

theorem zeroes (c k n : ℕ) :
    gap c k (List.replicate n 0) = gap c k [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,gap_cons];simp [ih]

theorem balanced_box {m n a c k : ℕ} {B : ℝ} (extra : c+m ≠ 0)
    (h : envelope (m+n) a c k B) :
    volume (List.replicate m poles) * ‖gap (c+m) k []‖ ≤ B := by
  rw [← zeroes (c+m) k n]
  unfold envelope at h
  split at h
  next e =>
    subst c
    cases m with
    | zero => simp at extra
    | succ m =>
      have u := variation k poles (List.replicate m poles) (List.replicate n 0) B (by
        intro xs ys hx hy
        exact h _ _ (head_test (m+1) n a xs (by rwa [List.replicate_succ]))
          (head_test (m+1) n a ys (by rwa [List.replicate_succ])))
      rw [List.length_cons,List.length_replicate] at u
      rw [List.replicate_succ,Nat.zero_add]
      exact u
  next _ =>
    have u := grow_box k (List.replicate m poles) (List.replicate n 0) c B
      (fun xs hx => h _ (head_test m n a xs hx))
    rw [List.length_replicate] at u
    exact u

end Direct.Fan
