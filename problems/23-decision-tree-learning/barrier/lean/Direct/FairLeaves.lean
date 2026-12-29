import Direct.FairInput

/-!
Entropy in a form with no logarithms or rounding of the query costs.
For M ≤ 2^k leaves, the mean number of fresh reads is at most k.
A supporting line to 2^d at integer depth k suffices.
-/

open UniformBarrier Finset
noncomputable section
namespace Direct.UniformCost
set_option maxHeartbeats 1400000

variable {I : Type} [DecidableEq I] [Fintype I]
abbrev DTree (I : Type) := UniformBarrier.Tree I

def fresh : DTree I → Box I → Input I → ℚ
  | .leaf _, _, _ => 0
  | .ask i l t, r, x =>
    if r i = none then
      1 + if x i then fresh t (set r i true) x else fresh l (set r i false) x
    else if x i then fresh t r x else fresh l r x

def prune : DTree I → Box I → DTree I
  | .leaf b, _ => .leaf b
  | .ask i l t, r =>
    match r i with
    | none => .ask i (prune l (set r i false)) (prune t (set r i true))
    | some false => prune l r
    | some true => prune t r

theorem prune_run (t : DTree I) (r : Box I) (x : Input I) (hx : x ∈ cube r) :
    (prune t r).run x = t.run x ∧ reads (prune t r) x = fresh t r x := by
  induction t generalizing r with
  | leaf b => exact ⟨rfl,rfl⟩
  | ask i l t il it =>
    cases h : r i with
    | some b =>
      have e : x i = b := by simpa [h,eq_comm] using (mem r x).mp hx i
      cases b
      · simpa [prune,h,UniformBarrier.Tree.run,fresh,e] using il r hx
      simpa [prune,h,UniformBarrier.Tree.run,fresh,e] using it r hx
    | none =>
      cases e : x i with
      | false =>
        obtain ⟨v,w⟩ := il (set r i false) ((split_at h false x).mpr ⟨hx,e⟩)
        simp [prune,h,UniformBarrier.Tree.run,fresh,reads,e,v,w]
      | true =>
        obtain ⟨v,w⟩ := it (set r i true) ((split_at h true x).mpr ⟨hx,e⟩)
        simp [prune,h,UniformBarrier.Tree.run,fresh,reads,e,v,w]

omit [DecidableEq I] [Fintype I] in
theorem positive (t : DTree I) : 1 ≤ t.leaves := by
  induction t with
  | leaf => exact Nat.le_refl _
  | ask i l t il it => rw [UniformBarrier.Tree.leaves]; omega

omit [Fintype I] in
theorem pointwise (t : DTree I) (r : Box I) (x : Input I) :
    fresh t r x + 1 ≤ (t.leaves : ℚ) := by
  induction t generalizing r with
  | leaf => simp [fresh,UniformBarrier.Tree.leaves]
  | ask i l t il it =>
    have a : (1:ℚ) ≤ l.leaves := by exact_mod_cast positive l
    have b : (1:ℚ) ≤ t.leaves := by exact_mod_cast positive t
    rw [fresh,UniformBarrier.Tree.leaves,Nat.cast_add]
    split
    · cases x i
      · change 1 + fresh l (set r i false) x + 1 ≤ _
        linarith only [il (set r i false),b]
      · change 1 + fresh t (set r i true) x + 1 ≤ _
        linarith only [it (set r i true),a]
    cases x i
    · change fresh l r x + 1 ≤ _
      linarith only [il r,b]
    · change fresh t r x + 1 ≤ _
      linarith only [it r,a]

theorem supporting (k : ℕ) : (2:ℚ)^k * (1-(k:ℚ)) ≤ 1 := by
  cases k with
  | zero => norm_num
  | succ k =>
    have h : 1-((k.succ : ℕ) : ℚ) ≤ 0 := by
      rw [Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℚ) k]
    exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by norm_num) _) h).trans zero_le_one

def shifted (t : DTree I) (r : Box I) (k : ℕ) : ℚ :=
  (2:ℚ)^k * tot r (fun x => fresh t r x + 1 - k)

theorem fresh_bound (t : DTree I) (r : Box I) (k : ℕ) :
    shifted t r k ≤ (cube r).card * (t.leaves : ℚ) := by
  induction t generalizing r k with
  | leaf b =>
    have a := mul_le_mul_of_nonneg_left (supporting k)
      (Nat.cast_nonneg (α := ℚ) (cube r).card)
    simp only [shifted,tot,fresh,zero_add,sum_const,nsmul_eq_mul,
      UniformBarrier.Tree.leaves,Nat.cast_one]
    linarith only [a]
  | ask i l t il it =>
    cases hi : r i with
    | some b =>
      have e (x) (hx : x ∈ cube r) : x i = b := by
        simpa [hi,eq_comm] using (mem r x).mp hx i
      have e' : shifted (.ask i l t) r k = shifted (if b then t else l) r k := by
        unfold shifted tot
        congr 1
        exact sum_congr rfl fun x hx => by cases b <;> simp [fresh,hi,e x hx]
      rw [e',UniformBarrier.Tree.leaves,Nat.cast_add]
      have p := Nat.cast_nonneg (α := ℚ) (cube r).card
      cases b
      · exact (il r k).trans (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (Nat.cast_nonneg _)) p)
      exact (it r k).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Nat.cast_nonneg _)) p)
    | none =>
      cases k with
      | zero =>
        have a := @pointwise I _ (.ask i l t) r
        unfold shifted tot
        rw [pow_zero,one_mul]
        refine le_trans (b := ∑ _ ∈ cube r, ((UniformBarrier.Tree.ask i l t).leaves : ℚ)) ?_ ?_
        · exact sum_le_sum (fun x _ => by simpa using a x)
        simp
      | succ k =>
        have e : shifted (.ask i l t) r (k+1) =
            2*(shifted l (set r i false) k + shifted t (set r i true) k) := by
          unfold shifted
          rw [sum_at hi,pow_succ,Nat.cast_succ,← mul_add,mul_comm _ (2:ℚ),mul_assoc]
          congr 3
          · refine sum_from_child hi _ _ ?_
            intro x hx
            simp [fresh,hi,hx]
            ring
          · refine sum_from_child hi _ _ ?_
            intro x hx
            simp [fresh,hi,hx]
            ring
        have a := il (set r i false) k
        have b := it (set r i true) k
        rw [equal_halves hi] at a
        rw [e,UniformBarrier.Tree.leaves,Nat.cast_add,card_at hi]
        linarith only [a,b]

theorem leaf_bound {f : Input I → Bool} {K : ℚ} (H : Bound f K)
    (T : DTree I) (k : ℕ) (h : T.leaves ≤ 2^k) :
    K * (∑ x : Input I, if T.run x = f x then (1:ℚ) else -1)
      ≤ (Fintype.card (Input I) : ℚ) * k := by
  have m : cube (blank : Box I) = univ := by ext x; simp [mem,fits,blank]
  have a (x) := prune_run T blank x (by rw [m]; exact mem_univ x)
  have lower := average_cost H (prune T blank)
  simp only [fun x => (a x).1,fun x => (a x).2] at lower
  refine lower.trans ?_
  have b := fresh_bound T blank k
  unfold shifted tot at b
  rw [m,card_univ] at b
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at b
  have c : (T.leaves : ℚ) ≤ 2^k := by exact_mod_cast h
  have e := mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α := ℚ) (Fintype.card (Input I)))
  apply le_of_mul_le_mul_left _ (pow_pos (by norm_num : (0:ℚ)<2) k)
  linarith only [b,e]

end Direct.UniformCost
