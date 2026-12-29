import Direct.FairEntropy

/-!
The cost of the target in the absence of all edges, before inserting
the independent sign. All block sizes are parameters. The two parity
operations are ordinary sums of input bits reduced modulo two.
-/
open Finset UniformBarrier
noncomputable section
namespace Direct.UniformCost
namespace Width

set_option maxHeartbeats 1400000
variable {n : ℕ}

def parity (n : ℕ) (x : Input (Fin n)) : Bool :=
  decide ((∑ i, (x i).toNat) % 2 = 1)

def term : Pin → ℚ
  | none => 0
  | some false => 1
  | some true => -1

def signal (r : Box (Fin n)) : ℚ := -(∏ i, term (r i))
def work (r : Box (Fin n)) : ℚ := ∑ i, amount (r i)

theorem neutral (r : Box (Fin n)) (i : Fin n) (h : r i = none) :
    signal r = 0 := by
  rw [signal,prod_eq_zero (mem_univ i) (by simp [h,term]),neg_zero]

theorem end_value (x : Input (Fin n)) : signal (full x) = sign (parity n x) := by
  have e (b : Bool) : term (some b) = (-1:ℚ)^b.toNat := by
    cases b <;> simp [term]
  simp only [signal, full, e, Finset.prod_pow_eq_pow_sum, parity]
  generalize (∑ i, (x i).toNat) = z
  have h : ∀ t : ℕ, -((-1 : ℚ)^t) = sign (decide (t % 2 = 1)) := by
    intro t
    rw [show t = 2 * (t / 2) + t % 2 from (Nat.div_add_mod t 2).symm, pow_add,
      pow_mul]
    rcases Nat.mod_two_eq_zero_or_one t with a | a <;> norm_num [a,sign]
  exact h z

theorem cases_signal (r : Box (Fin n)) :
    (signal r = 0 ∧ 0 ≤ work r) ∨ (|signal r| = 1 ∧ work r = n) := by
  by_cases h : ∃ i, r i = none
  · obtain ⟨i,e⟩ := h
    refine Or.inl ⟨neutral r i e, sum_nonneg ?_⟩
    intro j _
    cases r j <;> norm_num [amount]
  push_neg at h
  let x : Input (Fin n) := fun i => (r i).getD false
  have hfull : r = full x := by
    funext i
    have eq := h i
    cases a : r i
    · exact (eq a).elim
    · simp [x,a,full]
  rw [hfull,end_value]
  right
  constructor
  · cases parity n x <;> norm_num [sign]
  · simp [work,full,amount]

theorem update_signal (r : Box (Fin n)) (i : Fin n) (b : Bool) :
    signal (set r i b) =
      - (term (some b) * ∏ j ∈ univ.erase i, term (r j)) := by
  rw [signal, ← mul_prod_erase _ _ (mem_univ i)]
  simp only [set,Function.update_self]
  congr 2
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem update_work (r : Box (Fin n)) (i : Fin n) (b : Bool) (h : r i = none) :
    work (set r i b) = work r + 1 := by
  unfold work
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => amount (r j))
    (mem_univ i)]
  have e : (∑ j ∈ univ.erase i, amount (set r i b j)) =
      ∑ j ∈ univ.erase i, amount (r j) := by
    apply sum_congr rfl
    intro j hj
    rw [set, Function.update_of_ne (mem_erase.mp hj).1]
  rw [e,h]
  simp [set,amount,add_comm]

def certified (hn : 0 < n) : Bound (parity n) (n:ℚ) where
  bias := signal
  pay := work
  nonneg := Nat.cast_nonneg _
  start := neutral _ ⟨0,hn⟩ rfl
  initial := by simp [work,blank,amount]
  atEnd := end_value
  bounded r := by
    rcases cases_signal r with ⟨a,_⟩ | ⟨a,_⟩ <;> norm_num [a]
  cover r := by
    rcases cases_signal r with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [a,b]
  mart r i h := by
    rw [update_signal,update_signal,neutral r i h]
    simp [term]
  price r i h := by
    rw [update_work _ i _ h,update_work _ i _ h]
    linarith

abbrev Coord (j k r : ℕ) := Fin k × (stage j).Coord × Fin r

def empty (j k r : ℕ) : Input (Coord j k r) → Bool :=
  compose (parity k) (compose (stage j).target (parity r))

theorem bound (j k r a : ℕ) (hk : 0 < k) (hr : 0 < r)
    (T : DTree (Coord j k r)) (small : T.leaves ≤ 2^a) :
    ((r:ℚ) * (9/2)^(j+1) * k) *
      (Fintype.card (Input (Coord j k r)) - 2 * (miss (empty j k r) T : ℚ)) ≤
    (Fintype.card (Input (Coord j k r)) : ℚ) * a := by
  have H := (certified hk).comp ((stage j).cost.comp (certified hr))
  rw [← corr]
  exact leaf_bound H T a small

end Width
end Direct.UniformCost
