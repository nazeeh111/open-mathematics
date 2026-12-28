import Direct.FairStages

/-!
Logarithmic size bound with no rounding of log₂ M. At an unpinned
query the two child populations agree. Multiplying the child bounds
uses only 4ab ≤ (a+b)². The final statement is entirely over ℕ.
-/
open UniformBarrier Finset
noncomputable section
namespace Direct.UniformCost
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8000

variable {I : Type} [DecidableEq I] [Fintype I]

/-- Number of fresh probes on the current path. -/
def newBits : DTree I → Box I → Input I → ℕ
  | .leaf _, _, _ => 0
  | .ask i l t, r, x =>
    if r i = none then
      1 + if x i then newBits t (set r i true) x else newBits l (set r i false) x
    else if x i then newBits t r x else newBits l r x

omit [Fintype I] in
theorem cast_bits (t : DTree I) (r : Box I) (x : Input I) :
    (newBits t r x : ℚ) = fresh t r x := by
  induction t generalizing r with
  | leaf => simp [newBits,fresh]
  | ask i l t il it =>
    cases e : r i <;> cases h : x i <;> simp [newBits,fresh,e,h,il,it]

theorem union_exact {r : Box I} {i : I} (h : r i = none) (F : Input I → ℕ) :
    (∑ x ∈ cube r, F x) =
      (∑ x ∈ cube (set r i false), F x) + (∑ x ∈ cube (set r i true), F x) := by
  have a := sum_at h (fun x => (F x : ℚ))
  simp only [tot,← Nat.cast_sum] at a
  exact_mod_cast a

theorem children_exact {r : Box I} {i : I} (h : r i = none) :
    (cube r).card = 2 * (cube (set r i true)).card := by exact_mod_cast card_at h

def volume (t : DTree I) (r : Box I) := ∑ x ∈ cube r, newBits t r x

theorem volume_child {r : Box I} {i : I} (h : r i = none) (l t : DTree I) (b : Bool) :
    (∑ x ∈ cube (set r i b), newBits (.ask i l t) r x) =
      (cube (set r i b)).card + volume (if b then t else l) (set r i b) := by
  unfold volume
  have c : (cube (set r i b)).card =
      ∑ _ ∈ cube (set r i b), (1:ℕ) := by simp
  rw [c,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x hx
  have e := ((split_at h b x).mp hx).2
  cases b <;> simp [newBits,h,e]

theorem am (a b : ℕ) : 2^2 * a*b ≤ (a+b)^2 := by
  rcases le_total a b with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  nlinarith

theorem integer_entropy (t : DTree I) (r : Box I) :
    2^volume t r ≤ t.leaves ^ (cube r).card := by
  induction t generalizing r with
  | leaf b => simp [volume,newBits,UniformBarrier.Tree.leaves]
  | ask i l t il it =>
    rw [UniformBarrier.Tree.leaves]
    cases hi : r i with
    | some b =>
      have e : volume (.ask i l t) r = volume (if b then t else l) r := by
        refine sum_congr rfl ?_
        intro x hx
        have c : x i = b := by simpa [hi,eq_comm] using (mem r x).mp hx i
        cases b <;> simp [newBits,hi,c]
      rw [e]
      cases b
      · exact (il r).trans (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
      exact (it r).trans (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)
    | none =>
      have e : volume (.ask i l t) r =
          2*(cube (set r i true)).card + volume l (set r i false) +
            volume t (set r i true) := by
        unfold volume
        rw [union_exact hi,volume_child hi l t false,volume_child hi l t true,
          equal_halves hi]
        simp only [volume,Bool.false_eq_true,↓reduceIte]
        omega
      have a := il (set r i false)
      rw [equal_halves hi] at a
      have b := it (set r i true)
      rw [e,children_exact hi,pow_add,pow_add,pow_mul,pow_mul]
      refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ a) b) ?_
      rw [← mul_pow,← mul_pow]
      exact Nat.pow_le_pow_left (am _ _) _

theorem pruned_cost {f : Input I → Bool} {K : ℚ} (H : Bound f K)
    (t : DTree I) :
    K * ((Fintype.card (Input I) : ℚ) - 2 * (miss f t : ℚ)) ≤ volume t blank := by
  have m : cube (blank : Box I) = univ := by ext x; simp [mem,fits,blank]
  have a (x) := prune_run t blank x (by rw [m]; exact mem_univ x)
  have b := average_cost H (prune t blank)
  simp only [fun x => (a x).1,fun x => (a x).2] at b
  rw [← corr,volume,m,Nat.cast_sum]
  simp only [cast_bits]
  exact b

/-- 2^(9^j * (number correct minus number wrong)) ≤
M^(2^j * cube size). Truncation of a negative advantage gives
exponent zero, hence the trivial bound 1 ≤ M^... . -/
theorem integer_size (j : ℕ) (t : DTree (stage j).Coord) :
    2^(9^(j+1) * (Fintype.card (Input (stage j).Coord) -
         2 * miss (stage j).target t)) ≤
      t.leaves ^ (Fintype.card (Input (stage j).Coord) * 2^(j+1)) := by
  have p := pruned_cost (stage j).cost t
  let n := Fintype.card (Input (stage j).Coord)
  let e := miss (stage j).target t
  have k : 9^(j+1) * (n - 2*e) ≤ volume t blank * 2^(j+1) := by
    by_cases h : 2*e ≤ n
    · have d : ((9:ℚ)/2)^(j+1) * ((n:ℚ)-2*e) ≤ volume t blank := p
      rw [div_pow,div_mul_eq_mul_div] at d
      have a := (div_le_iff₀ (by exact pow_pos (by norm_num : (0:ℚ)<2) (j+1))).mp d
      have b : (9:ℚ)^(j+1) * ((↑(n-2*e)):ℚ) ≤ (volume t blank : ℚ) * 2^(j+1) := by
        rw [Nat.cast_sub h]
        simpa using a
      exact_mod_cast b
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),mul_zero]
    exact Nat.zero_le _
  have a := integer_entropy t blank
  have m : cube (blank : Box (stage j).Coord) = univ := by ext x; simp [mem,fits,blank]
  rw [m,card_univ] at a
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) k).trans ?_
  rw [pow_mul,pow_mul]
  exact Nat.pow_le_pow_left a _

end Direct.UniformCost
