import Direct.RepeatCutLists
import Direct.RepeatPivotCells

/-!
# Testing the learned tree on the same sample

An unmarked error is a disagreement on a path with no surviving pair.
Intersect output paths with target leaves only on those paths. Cylinder
discrepancy then controls the unmarked error by the fraction of sample
indices missed by the lists, even for lists chosen from the sample.
-/

open Finset UniformBarrier Direct.Repetition.Filter Direct.Repetition.Pivot
open scoped Classical
noncomputable section
namespace Direct.Repetition.Cut

variable {I J U V : Type} [DecidableEq I]
  {P : U → Finset I} {N : V → Finset I} {A : Finset U} {B : Finset V}

def UnmarkedError (P : U → Finset I) (N : V → Finset I) (A : Finset U) (B : Finset V)
    (t : DT I) (u : Batch I) (x : Input I) : Prop :=
  (output P A u).run x ≠ t.run x ∧ ¬ (run (rows P N) x (A ×ˢ B) u).Nonempty

variable [Fintype I] [Fintype J] {Q : J → Input I} {e : ℕ}
  {C : Finset (Input I)} {S : Finset I}

theorem unmarked_close (acc : Accurate Q e) (t : DT I) (u : Batch I) (hc : Cell C S) :
    Close Q ((output P A u).leaves * t.leaves * e)
      (portion C (UnmarkedError P N A B t u)) := by
  induction u generalizing C S A B with
  | stop =>
    by_cases live : (A ×ˢ B).Nonempty
    · have empty : portion C (UnmarkedError P N A B t .stop) = ∅ := by
        apply not_nonempty_iff_eq_empty.mp
        rintro ⟨x,m⟩
        exact (mem_filter.mp m).2.2 live
      rw [empty]
      simp [Close,hits]
    · have same : Pinning (id : Input I → Input I) := fun _ => Or.inl fun _ => rfl
      have eq : portion C (UnmarkedError P N A B t .stop) =
          portion C (fun x => (output P A .stop).run x ≠ t.run x) := by
        ext x
        simp only [portion,mem_filter,UnmarkedError,run,live,not_false_eq_true,and_true]
      rw [eq]
      exact acc.compare (output P A .stop) t same same hc
  | ask i l h il ih =>
    have eq : portion C (UnmarkedError P N A B t (.ask i l h)) =
        C.filter fun x => if x i then UnmarkedError P N A (outside N B i) t h x
          else UnmarkedError P N (outside P A i) B t l x := by
      ext x
      cases v : x i <;> simp [portion,UnmarkedError,run,output,UniformBarrier.Tree.run,
        v,keep_low,keep_high]
    rw [eq,output,UniformBarrier.Tree.leaves,Nat.add_mul,Nat.add_mul]
    exact Close.split (fun x => x i) _ _
      (il (A := outside P A i) (B := B) (hc.branch i false))
      (ih (A := A) (B := outside N B i) (hc.branch i true))

omit [DecidableEq I] [Fintype I] [Fintype J] in
theorem fraction_bound {x y m n z : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a : x*m ≤ y*n + z) :
    (x : ℚ) / n ≤ (y : ℚ) / m + (z : ℚ) / ((n : ℚ)*m) := by
  have u : 0 < (m : ℚ) := Nat.cast_pos.mpr hm
  have v : 0 < (n : ℚ) := Nat.cast_pos.mpr hn
  have b : (x : ℚ) * m ≤ (y : ℚ) * n + z := by exact_mod_cast a
  calc
    _ = (x : ℚ) * m / ((n : ℚ)*m) := (mul_div_mul_right _ _ u.ne').symm
    _ ≤ ((y : ℚ) * n + z) / ((n : ℚ)*m) := div_le_div_of_nonneg_right b (mul_pos v u).le
    _ = _ := by rw [add_div,mul_comm (y : ℚ),mul_div_mul_left _ _ v.ne']

section
variable {D : Type} [LinearOrder D] [Fintype D] [Nonempty J]
  {p : U → Finset D} {n : V → Finset D} {t : DT D} {r L k : ℕ} {W : J → Input D}

/-- The normalized discrepancy is e divided by the product of the
sample size and the cube size. The hidden tree enters only as a proof
witness and as the target for the error calculation. -/
theorem sample_error (data : Lists p n A B t r L) (pos : 0 < k) (enough : 4*(r*L) ≤ 2^k)
    (batches : ℕ) (acc : Accurate W e) :
    ((errors t (learn p n A B k batches)).card : ℚ) / Fintype.card (Input D) ≤
      (hits W (missed p n A B t) : ℚ) / Fintype.card J +
      (2^(batches*(k+k)) * (t.leaves : ℚ)) *
        ((e : ℚ) / ((Fintype.card (Input D) : ℚ) * Fintype.card J)) +
      (A.card : ℚ) * B.card / 2^(batches*k) := by
  let u := trials p n A B k batches
  let E := portion univ (UnmarkedError p n A B t u)
  have base : Cell (univ : Finset (Input D)) ∅ := by simp [Cell,Agrees]
  have close : Close W ((output p A u).leaves * t.leaves * e) E :=
    unmarked_close acc t u base
  have sub : hits W E ≤ hits W (missed p n A B t) := by
    apply card_le_card
    intro j hj
    have err : UnmarkedError p n A B t u (W j) := (mem_filter.mp (mem_filter.mp hj).2).2
    exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr
      ⟨mem_univ _,fun cov => err.2 (error_marked _ cov err.1)⟩⟩
  have leaves : (output p A u).leaves ≤ 2^(batches*(k+k)) :=
    (trials_bound data pos enough batches).2.2.1
  have count := close.2.trans (Nat.add_le_add (Nat.mul_le_mul_right _ sub)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ leaves)))
  have estimate := fraction_bound Fintype.card_pos Fintype.card_pos count
  refine (error_split data pos enough batches E ?_).trans (add_le_add ?_ le_rfl)
  · intro x wrong stop
    exact mem_filter.mpr ⟨mem_univ _,wrong,stop⟩
  · rw [← mul_div_assoc]
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using estimate

end
end Direct.Repetition.Cut
