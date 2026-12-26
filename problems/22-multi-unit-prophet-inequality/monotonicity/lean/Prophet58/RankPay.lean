import Prophet58.RankMass

/-! Each test chooses one of the two linear terms of the coverage at
every interior cell of the shorter problem. Forced selections use q. -/
namespace Prophet58.Rank
noncomputable section
open Finset

abbrev Test := ℕ → ℕ → Bool

def price (q : ℝ) (a : Test) (j b : ℕ) (s : Bool) : ℝ :=
  if b = 0 ∨ a j b then q else if s then 1 else 0

def score (q : ℝ) (a : Test) : ℕ → ℕ → Bits → ℝ
  | _, _, [] => 0
  | j, b, true :: l => price q a j b true + score q a (j-1) b l
  | j, b, false :: l =>
    (if j=0 then 0 else price q a j b false) + score q a j (b-1) l

def cell (q : ℝ) (a : Test) (j b : ℕ) (l : Bits) (i : ℕ) :=
  score q a j (if i<b then b-1 else b) (erase i b l)

def fee (M : ℕ) (q : ℝ) (a : Test) (j b : ℕ) (l : Bits) (v : Vec) :=
  ∑ i ∈ range M, v i * cell q a j b l i

def projected (M : ℕ) (q : ℝ) (a : Test) (j b : ℕ) (y : ℝ) (v : Vec) (t : Tree) :=
  avg t (fun l => fee M q a j b l (posterior M t b y v l))

variable {M j b i : ℕ} {y cap : ℝ} {t : Tree} {v : Vec} {l : Bits}

theorem price_layer (q : ℝ) (a : Test) (j b : ℕ) (s u : ℝ) :
    layer q s u ≤ s*price q a j b true + u*price q a j b false := by
  unfold price layer
  split
  · exact (min_le_right _ _).trans_eq (by ring)
  simp

theorem score_full (q : ℝ) (a : Test) (b : ℕ) :
    score q a 0 b (List.replicate b false) = 0 := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [List.replicate_succ,score,if_true,Nat.add_sub_cancel,zero_add,ih]

theorem score_forced (q : ℝ) (a : Test) (j : ℕ) :
    score q a j 0 (List.replicate j true) = q*j := by
  induction j with
  | zero => simp [score]
  | succ j ih =>
    rw [List.replicate_succ,score,Nat.add_sub_cancel,ih]
    simp [price,Nat.cast_succ]
    ring

theorem erase_zeros (i b : ℕ) :
    erase i b (List.replicate b false) =
      List.replicate (if i<b then b-1 else b) false := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [List.replicate_succ,erase,ih]
    split
    · rw [if_pos (by omega : i<b+1),Nat.add_sub_cancel]
    rw [← List.replicate_succ]
    congr 1
    split_ifs <;> omega

theorem fee_full (q : ℝ) (a : Test) (M b : ℕ) (v : Vec) :
    fee M q a 0 b (List.replicate b false) v = 0 := by
  unfold fee cell
  simp only [erase_zeros,score_full,mul_zero,sum_const_zero]

theorem fee_forced (q : ℝ) (a : Test) (M j : ℕ) (v : Vec) :
    fee M q a j 0 (List.replicate j true) v = mass M v * (q*j) := by
  have e (i : ℕ) := (trues j).unchanged (Nat.zero_le i)
  simp only [fee,cell,Nat.not_lt_zero,if_false,e,score_forced,mass,sum_mul]

theorem cell_take (q : ℝ) (a : Test) (j b i : ℕ) (l : Bits) :
    cell q a (j+1) (b+1) (true::l) i =
      cell q a j (b+1) l i + price q a (j+1) (b+1) true +
      if i<b+1 then price q a (j+1) b true - price q a (j+1) (b+1) true else 0 := by
  simp only [cell,erase,score,Nat.add_sub_cancel]
  split <;> ring

theorem erase_out (l : Bits) (e : b ≤ i) : erase i b l = l := by
  induction l generalizing b with
  | nil => rw [erase]
  | cons bit l ih =>
    cases bit with
    | true => rw [erase,ih e]
    | false =>
      cases b with
      | zero => rw [erase,ih e]
      | succ b => rw [erase,if_neg (by omega),ih (by omega)]

theorem cell_pass (q : ℝ) (a : Test) (j b i : ℕ) (l : Bits) :
    cell q a (j+1) (b+1) (false::l) i =
      cell q a (j+1) b l i +
      (if b+1 ≤ i then price q a (j+1) (b+1) false else 0) +
      (if i<b then price q a (j+1) b false else 0) := by
  rcases lt_trichotomy i b with h|rfl|h
  · simp [cell,erase,score,h,h.ne,show i<b+1 by omega,show ¬ b+1 ≤ i by omega,add_comm]
  · simp [cell,erase,erase_out l (le_refl i)]
  simp [cell,erase,score,h.ne',show ¬i<b by omega,show ¬ i<b+1 by omega,
    show b+1 ≤ i by omega,add_comm]

theorem prefix_sum (hb : b ≤ M) (u : ℝ) (v : Vec) :
    (∑ i ∈ range M, v i * if i<b then u else 0) = u * mass b v := by
  simp only [mul_ite,mul_zero,← sum_filter]
  rw [show (range M).filter (fun i => i < b) = range b by
    ext i
    simp only [mem_filter,mem_range]
    omega]
  rw [mass,← sum_mul,mul_comm]

theorem suffix_sum (M b : ℕ) (u : ℝ) (v : Vec) :
    (∑ i ∈ range M, v i * if b ≤ i then u else 0) = u * prior M b v := by
  simp only [mul_ite,mul_zero,← sum_filter]
  rw [show (range M).filter (fun i => b ≤ i) = Ico b M by
    ext i
    simp only [mem_filter,mem_range,mem_Ico,and_comm]]
  rw [prior,← sum_mul,mul_comm]

theorem fee_take (hb : b+1 ≤ M) (q : ℝ) (a : Test) (j : ℕ) (l : Bits) (v : Vec) :
    fee M q a (j+1) (b+1) (true::l) v = fee M q a j (b+1) l v +
      (price q a (j+1) b true - price q a (j+1) (b+1) true) * mass (b+1) v +
      mass M v * price q a (j+1) (b+1) true := by
  simp only [fee,cell_take,mul_add,sum_add_distrib]
  rw [prefix_sum hb,← sum_mul]
  unfold mass
  ring

theorem fee_pass (hb : b+1 ≤ M) (q : ℝ) (a : Test) (j : ℕ) (l : Bits) (v : Vec) :
    fee M q a (j+1) (b+1) (false::l) v = fee M q a (j+1) b l v +
      price q a (j+1) (b+1) false * prior M (b+1) v +
      price q a (j+1) b false * mass b v := by
  simp only [fee,cell_pass,mul_add,sum_add_distrib]
  rw [prefix_sum (show b ≤ M by omega),suffix_sum]

end
end Prophet58.Rank
