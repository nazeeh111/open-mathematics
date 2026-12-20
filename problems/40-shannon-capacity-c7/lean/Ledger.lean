import Wide
import BatchTable

/-!
Combine the integer factors for all interior batches and leaves.
A node can prescribe its alternatives in the given proportions
in each of its batches. These counts are integral at the chosen scale.
-/
namespace C7.Ledger
open C7.Batch C7.Pool
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000

structure BatchData where
  scale : Nat
  rows : List Batch.Row
  last : Bool

def data (a : BatchData) := a.rows.map (repeatRow a.scale)
def bins (a : BatchData) (ps : List Bucket) := ps.map (repeatBucket a.scale)
def size (Z : Nat) (a : BatchData) := a.scale*Z
def inside (Z : Nat) (a : BatchData) := if a.last then 0 else size Z a
def boundary (Z : Nat) (a : BatchData) := if a.last then size Z a else 0
def power (a : BatchData) := (data a).length + classes (data a)

def numerator (D : Nat) (ps : List Bucket) (a : BatchData) :=
  D^(places (bins a ps)) *
    ((if a.last then 1 else multi (amounts (data a))) * ways (data a))

def denominator (Z R : Nat) (ps : List Bucket) (a : BatchData) :=
  R^(size Z a) * (if a.last then prices (bins a ps) else fees (bins a ps))

def admissible (S Z : Nat) (t : List Batch.Row) (a : BatchData) : Prop :=
  0 < a.scale ∧ a.rows.map compress = t ∧ size Z a ≤ S

structure Checked (Z D R : Nat) (t : List Batch.Row) (ps : List Bucket) : Prop where
  total : (amounts t).sum = Z
  funded : Batch.funded t ps = true
  balances : reconcile t ps = true
  gains : t.all (goodRow Z D R) = true
  limit : t.length ≤ 16384

abbrev f : Nat := 10^12
abbrev g : Nat := 10^12+1

theorem one {S Z D R : Nat} {t : List Batch.Row} {ps : List Bucket} {a : BatchData}
    (table : Checked Z D R t ps) (ok : admissible S Z t a) :
    g^(inside Z a) * denominator Z R ps a ≤
      (S+1)^(power a) * f^(inside Z a) * 16384^(boundary Z a) * numerator D ps a := by
  obtain ⟨pos, refinement, fits⟩ := ok
  have step : (g*R)^(size Z a) * fees (bins a ps) ≤
      (size Z a+1)^(power a) * f^(size Z a) * D^(places (bins a ps)) *
      multi (amounts (data a)) * ways (data a) :=
    interior_of_table refinement table.total table.funded table.balances table.gains pos
  have poly := Nat.pow_le_pow_left (Nat.add_le_add_right fits 1) (power a)
  cases h : a.last with
  | false =>
    simp only [inside,boundary,denominator,numerator,h,Bool.false_eq_true,ite_false,
      Nat.pow_zero,Nat.mul_one]
    calc
      _ = (g*R)^(size Z a) * fees (bins a ps) := by rw [Nat.mul_pow,Nat.mul_assoc]
      _ ≤ _ := step
      _ ≤ (S+1)^(power a) * f^(size Z a) * D^(places (bins a ps)) *
          multi (amounts (data a)) * ways (data a) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ poly)))
      _ = _ := by ac_rfl
  | true =>
    simp only [inside,boundary,denominator,numerator,h,ite_true,Nat.pow_zero,Nat.one_mul,
      Nat.mul_one]
    have len : (data a).length ≤ 16384 := by
      have h0 := congrArg List.length refinement
      simpa [data] using Nat.le_trans (Nat.le_of_eq h0) table.limit
    have sz : (amounts (data a)).sum = size Z a := by
      have hz : (amounts a.rows).sum = Z :=
        (compressed a.rows (fun _ => false)).1.symm.trans (by rw [refinement]; exact table.total)
      exact (Batch.total a.rows a.scale).trans (congrArg (a.scale * ·) hz)
    have q := leaf sz step
    apply Nat.le_of_mul_le_mul_left (c:=g^(size Z a)) _ (Nat.pow_pos (by decide : 0 < g))
    calc
      _ = (g*R)^(size Z a) * prices (bins a ps) := by rw [Nat.mul_pow,Nat.mul_assoc]
      _ ≤ _ := q
      _ ≤ (S+1)^(power a) * (g*16384)^(size Z a) * D^(places (bins a ps)) *
          ways (data a) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul poly
          (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_succ f) len) _)))
      _ = _ := by rw [Nat.mul_pow g]; ac_rfl

def count (w : BatchData → Nat) (l : List BatchData) := (l.map w).sum
def product (w : BatchData → Nat) (l : List BatchData) := (l.map w).prod

theorem totals {S Z D R : Nat} {t : List Batch.Row} {ps : List Bucket} {l : List BatchData}
    (table : Checked Z D R t ps) (valid : ∀ a ∈ l, admissible S Z t a) :
    g^(count (inside Z) l) * product (denominator Z R ps) l ≤
      (S+1)^(count power l) * f^(count (inside Z) l) * 16384^(count (boundary Z) l) *
      product (numerator D ps) l := by
  induction l with
  | nil => simp [count,product]
  | cons a l ih =>
    have first := one table (valid a (List.mem_cons_self ..))
    have rest := ih (fun b h => valid b (List.mem_cons_of_mem a h))
    have q := Nat.mul_le_mul first rest
    simp only [count,product,List.map_cons,List.sum_cons,List.prod_cons,Nat.pow_add]
    unfold count product at q
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans q (Nat.le_of_eq (by ac_rfl)))

def extras (S E K : Nat) :=
  64^E * (16*10^40)^K * 4^(2100*(2*E+K+4*S))

/-- The two products in the hypothesis raw consist of integer multinomials,
price powers and the integer weights of the chosen alternatives. -/
theorem aggregate {S Z D R E K P I U V : Nat} {t : List Batch.Row}
    {ps : List Bucket} {l : List BatchData}
    (table : Checked Z D R t ps) (valid : ∀ a ∈ l, admissible S Z t a)
    (interior : count (inside Z) l = I) (leaves : count (boundary Z) l ≤ S)
    (terms : count power l ≤ P)
    (paid : 0 < product (denominator Z R ps) l)
    (raw : product (numerator D ps) l * U ≤
      extras S E K * product (denominator Z R ps) l * V) :
    g^I * U ≤ Wide.cost S E K P * f^I * V := by
  have e := totals table valid
  rw [interior] at e
  have hp := Nat.pow_le_pow_right (by omega : 0 < S+1) terms
  have hl := Nat.pow_le_pow_right (by decide : 0 < 16384) leaves
  apply Nat.le_of_mul_le_mul_left _ paid
  calc
    _ = g^I * product (denominator Z R ps) l * U := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ e
    _ = ((S+1)^(count power l) * f^I * 16384^(count (boundary Z) l)) *
        (product (numerator D ps) l * U) := by ac_rfl
    _ ≤ ((S+1)^P * f^I * 16384^S) * (extras S E K * product (denominator Z R ps) l * V) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ hp) hl) raw
    _ = _ := by unfold Wide.cost extras; ac_rfl


def fundedPrices (ps : List Bucket) : Bool :=
  ps.all (fun p => decide (0 < p.x ∧ 0 < p.y))

theorem price_pos {ps : List Bucket} (h : fundedPrices ps = true) (k : Nat) :
    0 < prices (ps.map (repeatBucket k)) := by
  induction ps with
  | nil => simp [prices]
  | cons p ps ih =>
    change (decide (0 < p.x ∧ 0 < p.y) && fundedPrices ps) = true at h
    have ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    have ⟨c,d⟩ := of_decide_eq_true a
    change 0 < (p.x^(k*p.a) * p.y^(k*p.b)) * prices (ps.map (repeatBucket k))
    exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos c) (Nat.pow_pos d)) (ih b)

theorem paid {ps : List Bucket} {Z R : Nat} (pos : 0 < R)
    (h : fundedPrices ps = true) (l : List BatchData) :
    0 < product (denominator Z R ps) l := by
  induction l with
  | nil => simp [product]
  | cons a l ih =>
    change 0 < denominator Z R ps a * product (denominator Z R ps) l
    apply Nat.mul_pos _ ih
    unfold denominator
    refine Nat.mul_pos (Nat.pow_pos pos) ?_
    have b : 0 < prices (bins a ps) := price_pos h _
    split
    · exact b
    · exact Nat.lt_of_lt_of_le b (fees_ge _)

open Seven Seven.Template C7.Across
variable {Ω A N C R L I O : Type}

/-- It suffices to count schedules by the raw multinomial products.
The local rules connect the schedule to the written words. -/
theorem from_batches {d S E K P c m : Nat}
    {Z J : Nat} {t : List Batch.Row} {ps : List Bucket} {l : List BatchData}
    (table : Checked Z Marked.base J t ps) (positive : 0 < J)
    (prices_ok : fundedPrices ps = true) (valid : ∀ a ∈ l, admissible S Z t a)
    (interior : count (inside Z) l = (10^24-1)*S) (leaves : count (boundary Z) l ≤ S)
    (terms : count power l ≤ P)
    (plans : List Ω) (w : Ω → Nat)
    (tree : Ω → Delay.Tree A N C R L I O)
    (members : Ω → List A) (encode : Ω → A → Seven.Template.Row)
    (unique : ∀ i ∈ plans, (members i).Nodup)
    (size : ∀ i ∈ plans, ∀ x ∈ members i, (encode i x).length = d)
    (scheduled : ∀ i ∈ plans, (tree i).Schedule)
    (localRules : ∀ i ∈ plans, (tree i).Local (fun x y => apart (encode i x) (encode i y)))
    (fixed : ∀ i ∈ plans, ∀ x y,
        (tree i).input x (tree i).root = (tree i).input y (tree i).root)
    (complete : ∀ i ∈ plans, ∀ x y,
        (tree i).output x (tree i).root = (tree i).output y (tree i).root → x = y)
    (pos : 0 < S) (period : 10^40 ≤ m) (length : 5*d ≤ 10^28*S)
    (rate : Marked.base ≤ c) (small : c ≤ 4*Marked.base)
    (poly : (S+1)^P ≤ 2^S) (ends : E ≤ S) (spares : 2*K ≤ S)
    (total : 0 < (plans.map w).sum)
    (raw : product (numerator Marked.base ps) l * ((c^5)^d * (plans.map w).sum) ≤
      extras S E K * product (denominator Z J ps) l *
        weighted plans w (fun i => score (c^5) (Marked.base^5) ((members i).map (encode i)))) :
    Code (Marked.smallest c (5*(m*d))) (5*(m*d)) := by
  exact Wide.from_average plans w tree members encode unique size scheduled localRules fixed
    complete pos period length rate small poly ends spares total
    (aggregate table valid interior leaves terms (paid positive prices_ok l) raw)

#print axioms C7.Ledger.paid
#print axioms C7.Ledger.from_batches
#print axioms C7.Ledger.one
#print axioms C7.Ledger.totals
#print axioms C7.Ledger.aggregate
end C7.Ledger
