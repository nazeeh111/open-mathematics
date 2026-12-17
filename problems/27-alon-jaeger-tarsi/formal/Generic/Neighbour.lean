import Generic.Sampling

/-!
# Preserving finitely many strict polynomial inequalities
-/

noncomputable section
namespace AJT.Weights.Path
open Polynomial Finset

def Near (c : ℝ) (P : ℝ → Prop) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x, |x-c| < δ → P x

variable {c : ℝ} {P Q : ℝ → Prop}

lemma Near.of_all (h : ∀ x, P x) : Near c P :=
  ⟨1,zero_lt_one,fun x _ => h x⟩

lemma Near.imp (p : Near c P) (h : ∀ x, P x → Q x) : Near c Q := by
  obtain ⟨d,hd,b⟩ := p
  exact ⟨d,hd,fun x u => h x (b x u)⟩

lemma Near.and (p : Near c P) (q : Near c Q) : Near c (fun x => P x ∧ Q x) := by
  obtain ⟨d,hd,b⟩ := p
  obtain ⟨e,he,f⟩ := q
  refine ⟨min d e, lt_min hd he, fun x h => ?_⟩
  exact ⟨b x (lt_of_lt_of_le h (min_le_left _ _)),f x (lt_of_lt_of_le h (min_le_right _ _))⟩

lemma Near.all {A : Type} [Fintype A] {q : A → ℝ → Prop} (p : ∀ a, Near c (q a)) :
    Near c (fun x => ∀ a, q a x) := by
  classical
  have aux (s : Finset A) : Near c (fun x => ∀ a ∈ s, q a x) := by
    induction s using Finset.induction_on with
    | empty => exact .of_all (by simp)
    | @insert a s _ h =>
      apply (h.and (p a)).imp
      rintro x ⟨u,v⟩ b hb
      rcases mem_insert.mp hb with e|e
      · exact e.symm ▸ v
      exact u b e
  simpa using aux univ

lemma Near.pick (p : Near c P) (m : ℕ) :
    ∃ f : Fin m → ℝ, Function.Injective f ∧ ∀ i, P (f i) := by
  obtain ⟨d,hd,H⟩ := p
  let z : ℝ := d / ((m : ℝ)+1)
  have hz : 0 < z := div_pos hd (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
  refine ⟨fun i => c + (i.val : ℝ)*z, ?_, ?_⟩
  · intro i j e
    exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ hz.ne' (add_left_cancel e)))
  · intro i
    apply H
    rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hz.le)]
    have hi : (i.val : ℝ) < m := Nat.cast_lt.mpr i.isLt
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right (lt_trans hi
      (lt_add_of_pos_right _ zero_lt_one)) hz)
    exact mul_div_cancel₀ _ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one).ne'

private lemma modulus (p : ℝ[X]) (c : ℝ) :
    ∃ k : ℝ, 0 < k ∧ ∀ x : ℝ, |x-c| ≤ 1 →
      |p.eval x - p.eval c| ≤ k * |x-c| := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨1,zero_lt_one,fun x _ => by simp [abs_nonneg]⟩
  | add p q hp hq =>
    obtain ⟨u,hu,fu⟩ := hp
    obtain ⟨v,hv,gv⟩ := hq
    refine ⟨u+v,add_pos hu hv,fun x hx => ?_⟩
    rw [eval_add,eval_add, add_mul, add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (fu x hx) (gv x hx))
  | monomial n a h =>
    obtain ⟨u,hu,fu⟩ := h
    let q := Polynomial.C a * X^n
    refine ⟨(1+|c|)*u + |q.eval c|,
      add_pos_of_pos_of_nonneg (mul_pos (add_pos_of_pos_of_nonneg zero_lt_one
        (abs_nonneg _)) hu) (abs_nonneg _), fun x hx => ?_⟩
    rw [pow_succ, ← mul_assoc]
    change |(q * X).eval x - (q * X).eval c| ≤ _
    simp only [eval_mul,eval_X]
    change |q.eval x * x - q.eval c * c| ≤ _
    have b : |x| ≤ 1 + |c| := by
      have l := abs_add_le (x-c) c
      rw [sub_add_cancel] at l
      exact l.trans (add_le_add hx le_rfl)
    rw [show q.eval x * x - q.eval c * c =
      x*(q.eval x-q.eval c) + q.eval c*(x-c) by ring,add_mul,mul_assoc]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul b (fu x hx) (abs_nonneg _) ((abs_nonneg _).trans b)) le_rfl

lemma positive (p : ℝ[X]) (h : 0 < p.eval c) :
    Near c (fun x => 0 < p.eval x) := by
  obtain ⟨k,hk,b⟩ := modulus p c
  refine ⟨min 1 (p.eval c / k),lt_min zero_lt_one (div_pos h hk),fun x hx => ?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hx
  have h3 := (lt_div_iff₀ hk).mp h2
  rw [mul_comm] at h3
  have upper := (b x h1.le).trans_lt h3
  linarith [(abs_lt.mp upper).1]

end AJT.Weights.Path
