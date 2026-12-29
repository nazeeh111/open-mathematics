import Direct.FairParity

/-! An independent sign preserves the cost bound, including for trees
that read the sign after several other bits or never read it. -/

open Finset UniformBarrier
noncomputable section
namespace Direct.UniformCost.Width

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8000

variable {I : Type} [DecidableEq I] {f : Input I → Bool} {K : ℚ}

def signed (f : Input I → Bool) (x : Input (Option I)) : Bool :=
  xor (x none) (f (fun i => x (some i)))

def part (r : Box (Option I)) : Box I := fun i => r (some i)

theorem split_none (r : Box (Option I)) (b : Bool) :
    part (set r none b) = part r := by
  funext j
  simp [part,set]

theorem split_some (r : Box (Option I)) (i : I) (b : Bool) :
    part (set r (some i) b) = set (part r) i b := by
  funext j
  simp [part,set,Function.update_apply]

def attach (C : Bound f K) : Bound (signed f) K where
  bias r := term (r none) * C.bias (part r)
  pay r := C.pay (part r)
  nonneg := C.nonneg
  bounded r := by
    have h := C.bounded (part r)
    rcases r none with _ | (_ | _)
    · simp [term]
    · simpa [term] using h
    · simpa [term] using h
  start := by simp [term,blank]
  initial := C.initial
  atEnd x := by
    have a : part (full x) = full (fun i => x (some i)) := rfl
    rw [a,C.atEnd,signed]
    cases e : x none <;> cases h : f (fun i => x (some i)) <;>
      simp [full,e,h,term,sign]
  cover r := by
    have h := C.cover (part r)
    have z := le_trans (mul_nonneg C.nonneg (abs_nonneg _)) h
    rcases r none with _ | (_ | _)
    · simpa [term] using z
    · simpa [term] using h
    · simpa [term] using h
  mart r i h := by
    cases i with
    | none =>
      rw [split_none,split_none,h]
      simp [set,term]
    | some i =>
      rw [split_some,split_some]
      have eq (b) : set r (some i) b none = r none := by simp [set]
      rw [eq,eq,← mul_add,C.mart _ _ h]
      ring
  price r i h := by
    cases i with
    | none => rw [split_none,split_none]; linarith
    | some i => rw [split_some,split_some]; exact C.price _ _ h

abbrev Domain (j k r : ℕ) := Option (Coord j k r)

/-- The exact lower bound on the logarithm of the number of leaves,
without rounding, for the signed empty-graph function. -/
theorem volume_bound (j k r : ℕ) (hk : 0 < k) (hr : 0 < r)
    (T : DTree (Domain j k r)) :
    2^(r*k*9^(j+1) * (Fintype.card (Input (Domain j k r)) -
      2 * miss (signed (empty j k r)) T)) ≤
    T.leaves ^ (Fintype.card (Input (Domain j k r)) * 2^(j+1)) := by
  have H := attach ((certified hk).comp ((stage j).cost.comp (certified hr)))
  let n := Fintype.card (Input (Domain j k r))
  let e := miss (signed (empty j k r)) T
  have cost : r*k*9^(j+1) * (n - 2*e) ≤ volume T blank * 2^(j+1) := by
    by_cases h : 2*e ≤ n
    · have p : (r:ℚ) * (9/2)^(j+1) * k * (n-2*(e:ℚ)) ≤ volume T blank :=
        pruned_cost H T
      rw [div_pow,← mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div] at p
      have a := (div_le_iff₀ (by exact pow_pos (by norm_num : (0:ℚ)<2) (j+1))).mp p
      have d : (r:ℚ)*k*9^(j+1) * ((↑(n-2*e)):ℚ) ≤ (volume T blank : ℚ) * 2^(j+1) := by
        rw [Nat.cast_sub h]
        push_cast
        linarith only [a]
      exact_mod_cast d
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),mul_zero]
    exact Nat.zero_le _
  have a := integer_entropy T blank
  have m : cube (blank : Box (Domain j k r)) = univ := by ext x; simp [mem,fits,blank]
  rw [m,card_univ] at a
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) cost).trans ?_
  rw [pow_mul,pow_mul]
  exact Nat.pow_le_pow_left a _

end Direct.UniformCost.Width
