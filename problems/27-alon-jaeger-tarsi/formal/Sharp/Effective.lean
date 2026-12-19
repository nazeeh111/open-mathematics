import Sharp.Shifts
import Generic.LocalPaths

/-!
# Removing a label and rescaling the count

Moving a private point in both directions forces two different
labels to intervene. One survives any fixed deletion.
-/

namespace AJT.Weights.Path.Sharp
open Finset
variable {p : ℕ} [Fact p.Prime]
  {X I : Type} [AddCommGroup X] [Module (ZMod p) X] [Fintype X] [Fintype I]

omit [Fintype X] in
/-- Choose a minimal set of coordinates distinguishing all points. -/
lemma select [DecidableEq I] (L : I → X →ₗ[ZMod p] ZMod p)
    (sep : ∀ x, (∀ i, L i x = 0) → x = 0) :
    ∃ S : Finset I, (∀ x, (∀ i ∈ S, L i x = 0) → x = 0) ∧
      ∀ j ∈ S, ∃ y, ∀ i ∈ S, L i y = (if i=j then 1 else 0) := by
  classical
  let P (s : Finset I) := ∀ x, (∀ i ∈ s, L i x = 0) → x = 0
  let T := univ.filter P
  have hm : univ ∈ T := mem_filter.mpr ⟨mem_univ _, fun x h => sep x (fun i => h i (mem_univ i))⟩
  obtain ⟨S,hs,minimal⟩ := T.exists_min_image Finset.card ⟨_,hm⟩
  have sp : P S := (mem_filter.mp hs).2
  refine ⟨S,sp,?_⟩
  intro j hj
  have no : ¬ P (S.erase j) := fun q =>
    (Nat.not_le_of_lt (card_erase_lt_of_mem hj)) (minimal _ (mem_filter.mpr ⟨mem_univ _,q⟩))
  unfold P at no
  obtain ⟨x,hn⟩ := not_forall.mp no
  obtain ⟨hx,xnz⟩ := _root_.not_imp.mp hn
  have n : L j x ≠ 0 := by
    intro e
    apply xnz
    apply sp
    intro i hi
    by_cases a : i=j
    · rwa [a]
    exact hx i (mem_erase.mpr ⟨a,hi⟩)
  refine ⟨(L j x)⁻¹ • x,?_⟩
  intro i hi
  by_cases a : i=j
  · simp [a,n]
  simp [a,hx i (mem_erase.mpr ⟨a,hi⟩)]

omit [Fintype X] [Fintype I] in
lemma after_drop (L : Option I → X →ₗ[ZMod p] ZMod p) (bad : Option I → ZMod p)
    (sep : ∀ x, (∀ i, L i x = 0) → x = 0)
    (cover : ∀ y, ∃ i, L i y = bad i)
    (priv : ∀ j, ∃ y, L j y = bad j ∧ ∀ i, i ≠ j → L i y ≠ bad i) :
    ∀ x, (∀ i, L (some i) x = 0) → x = 0 := by
  obtain ⟨y,hy,miss⟩ := priv none
  intro x h
  apply sep
  rintro (_|i)
  · obtain ⟨_|k,eq⟩ := cover (x+y)
    · rw [map_add,hy] at eq
      exact add_eq_right.mp eq
    rw [map_add,h,zero_add] at eq
    exact (miss (some k) (by simp) eq).elim
  exact h i

omit [Fintype X] [Fintype I] in
lemma move_both (hp : 3 ≤ p) (L : Option I → X →ₗ[ZMod p] ZMod p)
    (bad : Option I → ZMod p) (cover : ∀ y, ∃ i, L i y = bad i)
    (priv : ∀ j, ∃ y, L j y = bad j ∧ ∀ i, i ≠ j → L i y ≠ bad i)
    (j : I) :
    ∃ μ : I → ZMod p, μ j = 0 ∧ ∀ x, L (some j) x ≠ 0 →
      ∃ i, μ i ≠ 0 ∧ (L (some i) x = μ i ∨ L (some i) x = -μ i) := by
  obtain ⟨y,hy,miss⟩ := priv (some j)
  refine ⟨fun i => L (some i) y - bad (some i),sub_eq_zero.mpr hy,?_⟩
  intro x ne
  obtain ⟨a,h₁⟩ := cover (y-x)
  obtain ⟨b,h₂⟩ := cover (y+x)
  rw [map_sub] at h₁
  rw [map_add] at h₂
  have na : a ≠ some j := by
    rintro rfl
    rw [hy] at h₁
    exact ne (sub_eq_self.mp h₁)
  have nb : b ≠ some j := by
    rintro rfl
    rw [hy] at h₂
    exact ne (add_eq_left.mp h₂)
  have diff : a ≠ b := by
    rintro rfl
    have t : (2 : ZMod p) ≠ 0 := by
      have d : ((2 : ℕ) : ZMod p) ≠ 0 := by
        intro z
        have v := congrArg ZMod.val z
        rw [ZMod.val_natCast_of_lt (by omega : 2 < p),ZMod.val_zero] at v
        omega
      simpa using d
    have z : (2 : ZMod p)*L a x = 0 := by linear_combination h₂ - h₁
    rw [(mul_eq_zero.mp z).resolve_left t,sub_zero] at h₁
    exact miss a na h₁
  cases a with
  | some i =>
    refine ⟨i,sub_ne_zero.mpr (miss _ na),Or.inl ?_⟩
    dsimp only
    rw [← h₁,sub_sub_cancel]
  | none =>
    cases b with
    | none => exact (diff rfl).elim
    | some i =>
      refine ⟨i,sub_ne_zero.mpr (miss _ nb),Or.inr ?_⟩
      dsimp only
      rw [← h₂]
      ring

omit [Fintype X] [Fintype I] in
lemma hit_pair (hp : 3 ≤ p) (L : Option (Option I) → X →ₗ[ZMod p] ZMod p)
    (bad : Option (Option I) → ZMod p) (cover : ∀ y, ∃ i, L i y = bad i)
    (priv : ∀ j, ∃ y, L j y = bad j ∧ ∀ i, i ≠ j → L i y ≠ bad i) :
    (∀ i, Frame.Hit (K:=ZMod p) (X:=X) (fun k => L (some k)) (L (some i))) ∧
      Frame.Hit (K:=ZMod p) (X:=X) (fun k => L (some (some k))) (L (some none)) := by
  constructor
  · intro i
    obtain ⟨μ,_,h⟩ := move_both hp L bad cover priv i
    exact ⟨μ,h⟩
  obtain ⟨μ,z,h⟩ := move_both hp L bad cover priv none
  refine ⟨fun k => μ (some k),fun x ne => ?_⟩
  obtain ⟨_|i,pos,q⟩ := h x ne
  · exact (pos z).elim
  exact ⟨i,pos,q⟩

/-- An integer form of the limit as the number of samples increases. -/
lemma polynomial_error (m n : ℕ) :
    ∃ c : ℕ, ∀ L : ℕ, 0 < L → L * (L+n)^m ≤ (L+c)*L^m := by
  induction m with
  | zero => exact ⟨0,by simp⟩
  | succ m ih =>
    obtain ⟨c,h⟩ := ih
    refine ⟨c+n+c*n,fun L hL => ?_⟩
    rw [pow_succ,pow_succ,← mul_assoc]
    apply (Nat.mul_le_mul_right _ (h L hL)).trans
    have t : (L+c)*(L+n) ≤ (L+(c+n+c*n))*L := by
      have b := Nat.mul_le_mul_left (c*n) hL
      nlinarith only [b]
    rw [mul_right_comm (L+c),mul_comm (L^m),← mul_assoc]
    exact Nat.mul_le_mul_right _ t

lemma remove_error {p m n : ℕ}
    (h : ∀ L : ℕ, 0 < L → p*L^m ≤ 3^m*(L+n)^m) : p ≤ 3^m := by
  obtain ⟨c,g⟩ := polynomial_error m n
  let L := 3^m*c+1
  have pos : 0 < L := Nat.succ_pos _
  have e : (L*p)*L^m ≤ (3^m*(L+c))*L^m := by
    rw [mul_assoc,mul_assoc]
    apply (Nat.mul_le_mul_left L (h L pos)).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (g L pos)
  have q := Nat.le_of_mul_le_mul_right e (pow_pos pos _)
  by_contra! big
  have b := Nat.mul_le_mul_left L big
  have l : 3^m*c < L := Nat.lt_succ_self _
  nlinarith only [q,b,l]

#print axioms hit_pair
#print axioms remove_error
end AJT.Weights.Path.Sharp
