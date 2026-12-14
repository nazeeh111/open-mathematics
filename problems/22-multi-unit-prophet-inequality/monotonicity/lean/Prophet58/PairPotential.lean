import Prophet58.PairFee
import Prophet58.PairLine
import Prophet58.PairPieces

/-!
Interpret the two columns of the integer list as increments of two
functions on the time grid. The last row, of zero slope, is valid
forever since the permitted jump only gets smaller.
-/

namespace Prophet58.Pair
noncomputable section

def permit (n j : ℕ) (g : ℝ) := ∀ i ≤ n, allowed i j g

def Step (i : ℕ) (a b a' b' : ℝ) : Prop :=
  a ≤ a' ∧ a'-a ≤ b'-b ∧
  (∀ g u, 0 ≤ g → 0 ≤ u → permit i 6 g →
    u*(g^2-a)-penalty u ≤ 1024*(a'-a)) ∧
  (∀ g u, 0 ≤ g → 0 ≤ u → permit i 4 g →
    u*(g^2-(b-a))-penalty u ≤ 1024*(b'-b))

theorem step_of_test {i a b : ℕ} {v : Piece} (h : test i a b v = true) :
    Step i (toReal a) (toReal b) (toReal (a+v.da)) (toReal (b+v.db)) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨_,hab,hd⟩,h1⟩,h2⟩ := h
  rw [Step,add_real,add_real,add_sub_cancel_left,add_sub_cancel_left]
  exact ⟨le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) scale_pos.le),
    mono_real hd,fun _ _ hg hu ha => allowed_step hg hu (ha _ le_rfl) h1,
    fun _ _ hg hu ha => by rw [← sub_real a b hab];exact allowed_step hg hu (ha _ le_rfl) h2⟩

def safe (i : ℕ) (F G : ℕ → ℝ) : Prop :=
  ∀ n ≥ i, G n ≤ 727/2000 ∧ Step n (F n) (G n) (F (n+1)) (G (n+1))

theorem validated {i a b : ℕ} {vs : List Piece} (h : validate i a b vs = true) :
    ∃ F G : ℕ → ℝ, F i = toReal a ∧ G i = toReal b ∧ safe i F G := by
  induction vs generalizing i a b with
  | nil => simp [validate] at h
  | cons v vs ih =>
    cases vs with
    | nil =>
      simp only [validate,Bool.and_eq_true,decide_eq_true_eq] at h
      have hu : toReal b ≤ 727/2000 := by
        have a := (Nat.cast_le (α := ℝ)).mpr h.2.2
        push_cast at a
        rw [toReal,div_le_div_iff₀ scale_pos (by norm_num)]
        exact a
      have u := step_of_test h.1
      have h' := h.1
      simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h'
      have hd : v.da=0 := by omega
      rw [hd,h.2.1,Nat.add_zero,Nat.add_zero] at u
      refine ⟨fun _ => toReal a,fun _ => toReal b,rfl,rfl,?_⟩
      intro n hn
      exact ⟨hu,u.1,u.2.1,
        fun g t hg ht h => u.2.2.1 g t hg ht (fun k hk => h k (hk.trans hn)),
        fun g t hg ht h => u.2.2.2 g t hg ht (fun k hk => h k (hk.trans hn))⟩
    | cons v' vs =>
      simp only [validate,Bool.and_eq_true] at h
      obtain ⟨F,G,ha,hb,q⟩ := ih h.2
      have h1 := step_of_test h.1
      refine ⟨fun n => if n=i then toReal a else F n,
        fun n => if n=i then toReal b else G n,if_pos rfl,if_pos rfl,?_⟩
      intro n hn
      rcases hn.eq_or_lt with rfl|p
      · have hu := (q (i+1) le_rfl).1
        rw [hb] at hu
        simp only [ite_true,Nat.succ_ne_self,ite_false,ha,hb]
        exact ⟨(mono_real (Nat.le_add_right _ _)).trans hu,h1⟩
      · simp only [if_neg p.ne',if_neg (show n+1 ≠ i by omega)]
        exact q _ (by omega)

end
end Prophet58.Pair
