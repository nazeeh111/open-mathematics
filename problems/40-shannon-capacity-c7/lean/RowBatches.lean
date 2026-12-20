import Heights

/-!
The actual multiplicities of internal batches and leaves in (7).
There are F children per nonleaf and L batches per internal node.
Every batch uses the same list of rows, with all counts multiplied
by its prescribed integer scale.
-/
namespace C7.RowBatches
open C7.Heights C7.Batch C7.Ledger
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 30000

def groups (s : List Row) (m : Nat) : Nat → List BatchData
  | 0 => List.replicate m ⟨Heights.scale 0,s,true⟩
  | r+1 => List.replicate (m*L) ⟨window r,s,false⟩ ++ groups s (m*F) r

theorem repeat_count (w : BatchData → Nat) (a : BatchData) (m : Nat) :
    count w (List.replicate m a) = m * w a := by
  induction m with
  | zero => simp [count]
  | succ m ih =>
    rw [List.replicate_succ, Nat.succ_mul]
    change w a + count w (List.replicate m a) = _
    rw [ih,Nat.add_comm]

theorem append_count (w : BatchData → Nat) (xs ys : List BatchData) :
    count w (xs ++ ys) = count w xs + count w ys := by
  simp [count]

theorem payment (Z m r : Nat) : m*L*(window r*Z) = main Z m (r+1) := by
  rw [main,step,square,window]
  ac_rfl

theorem totals (Z : Nat) (s : List Row) (m r : Nat) :
    count (inside Z) (groups s m r) = r * main Z m r ∧
    count (boundary Z) (groups s m r) = main Z m r := by
  induction r generalizing m with
  | zero => simp [groups,repeat_count,inside,boundary,Ledger.size,main]
  | succ r ih =>
    have ⟨a,b⟩ := ih (m*F)
    rw [groups,append_count,append_count,repeat_count,repeat_count,a,b]
    change m*L*(window r*Z) + r*main Z (m*F) r = _ ∧
      m*L*0 + main Z (m*F) r = _
    rw [payment,Heights.one,Nat.succ_mul r, Nat.add_comm (main Z (m*F) r),Nat.mul_zero,Nat.zero_add]
    exact ⟨rfl,rfl⟩

theorem batch_power (k : Nat) (s : List Row) (b : Bool) :
    power ⟨k,s,b⟩ = s.length + classes s := by
  simp [power,data,classes,List.map_map,Function.comp_def,repeatRow]

theorem large (r : Nat) : 10^500 ≤ Heights.scale r := by
  have f : 0 < F := by decide
  simpa [Heights.scale,Heights.base] using Nat.mul_le_mul_left (10^500) (show 1 ≤ F^r from Nat.pow_pos f)

theorem between {m a b : Nat} (hm : 0 < m) (p : a ≤ b) : a ≤ m*b := by
  exact Nat.le_trans p (by simpa using Nat.mul_le_mul_right b (show 1 ≤ m from hm))

theorem batch {s t : List Row} (h : s.map compress = t)
    (small : s.length + classes s ≤ 10^30)
    {Z m r : Nat} : ∀ k b, 10^500 ≤ k → k*Z ≤ main Z m r →
      admissible (main Z m r) Z t ⟨k,s,b⟩ ∧
      (10^500*Z ≤ Ledger.size Z ⟨k,s,b⟩ ∧ power ⟨k,s,b⟩ ≤ 10^30) := by
  intro k b lo hi
  refine ⟨⟨Nat.lt_of_lt_of_le (by decide : 0 < 10^500) lo,h,hi⟩,
      Nat.mul_le_mul_right _ lo,?_⟩
  exact Nat.le_trans (Nat.le_of_eq (batch_power k s b)) small

theorem range {s t : List Row} (h : s.map compress = t)
    (small : s.length + classes s ≤ 10^30)
    (Z m r : Nat) (hm : 0 < m) :
    ∀ a ∈ groups s m r, admissible (main Z m r) Z t a ∧
      (10^500*Z ≤ Ledger.size Z a ∧ power a ≤ 10^30) := by
  induction r generalizing m with
  | zero =>
    intro a ha
    rw [groups] at ha
    have e := (List.mem_replicate.mp ha).2
    subst a
    exact batch h small _ _ (large 0) (between hm (Nat.le_refl _))
  | succ r ih =>
    intro a ha
    rw [groups,List.mem_append] at ha
    rcases ha with ha | ha
    · have e := (List.mem_replicate.mp ha).2
      subst a
      have first : 10^500 ≤ window r := between (by decide : 0 < L) (large r)
      have hi : window r * Z ≤ main Z m (r+1) := by
        rw [← payment]
        exact between (Nat.mul_pos hm (by decide : 0 < L)) (Nat.le_refl _)
      exact batch h small _ _ first hi
    · rw [Heights.one]
      exact ih (m*F) (Nat.mul_pos hm (by decide : 0 < F)) a ha

#print axioms C7.RowBatches.totals
#print axioms C7.RowBatches.range
end C7.RowBatches
