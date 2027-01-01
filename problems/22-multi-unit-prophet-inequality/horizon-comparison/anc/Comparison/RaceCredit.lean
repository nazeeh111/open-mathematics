import Comparison.RaceSum
import Comparison.OrderedPolicy

/-! Reserve the fees in the upper right rectangle. In the direction
of increasing passes an entire tail of the column is available.
The other direction uses a row. Along a path the sums telescope. -/
namespace Prophet58.Race
noncomputable section
open Set Finset
set_option maxHeartbeats 4900000
set_option maxRecDepth 6100

def rem (K : ℕ) (f : ℕ → ℝ) (i : ℕ) := ∑ l ∈ range K, if i ≤ l then f l else 0

variable {K M k m i b : ℕ} {p y : Field} {F : ℝ → ℝ} {f : ℕ → ℝ}

theorem rem_zero (K : ℕ) (f : ℕ → ℝ) : rem K f 0 = ∑ i ∈ range K, f i := by simp [rem]

theorem rem_end (K : ℕ) (f : ℕ → ℝ) : rem K f K = 0 :=
  sum_eq_zero fun _ h => if_neg (not_le.mpr (mem_range.mp h))

theorem rem_next (l : i < K) (f : ℕ → ℝ) :
    rem K f i = f i + rem K f (i+1) := by
  have v : ∀ j : ℕ, (if i ≤ j then f j else 0) =
      (if j=i then f i else 0) + (if i+1 ≤ j then f j else 0) := by
    intro j
    rcases lt_trichotomy j i with e|e|e
    · rw [if_neg (by omega),if_neg e.ne,if_neg (by omega),add_zero]
    · subst j; simp
    rw [if_pos e.le,if_neg e.ne',if_pos (show i+1 ≤ j from e),zero_add]
  unfold rem
  simp_rw [v]
  rw [sum_add_distrib]
  simp [l]

theorem rem_pos (hf : ∀ l < K, 0 ≤ f l) (i : ℕ) : 0 ≤ rem K f i := by
  apply Finset.sum_nonneg
  intro j e
  split
  · exact hf j (mem_range.mp e)
  exact le_rfl

structure Charge (F : ℝ → ℝ) : Prop where
  positive : ∀ q ∈ Ioo (0:ℝ) 1, 0 ≤ F q
  inc : MonotoneOn F (Ioo (0:ℝ) 1)

def purse (K M : ℕ) (p y : Field) (F : ℝ → ℝ) : Field :=
  fun i b => rem K (fun a => rem M (fun t => skips y a t * F (p a t)) b) i

def fee (F : ℝ → ℝ) (p : ℝ) := (1-p)*F p

namespace Plan
variable (g : Plan K M p y) (h : Shape K M p) (charge : Charge F)

include g h charge

theorem cash (i b : ℕ) : 0 ≤ purse K M p y F i b := by
  refine rem_pos (fun j hj => rem_pos (fun t ht => ?_) b) i
  exact mul_nonneg (g.mass hj ht).1 (charge.positive _ (h.live _ hj _ ht))

theorem row (hi : i < K) (hb : b < M) :
    skips y i b * F (p i b) + purse K M p y F (i+1) b ≤ purse K M p y F i b := by
  unfold purse
  rw [rem_next hi, rem_next hb]
  apply add_le_add _ le_rfl
  apply le_add_of_nonneg_right
  refine rem_pos (fun t ht => ?_) _
  exact mul_nonneg (g.mass hi ht).1 (charge.positive _ (h.live _ hi _ ht))

theorem column (hi : i < K) (hb : b < M) :
    y i b * F (p i b) + purse K M p y F i (b+1) ≤ purse K M p y F i b := by
  have tail : ∀ j, i ≤ j → j ≤ K →
      y j b * F (p i b) + purse K M p y F j (b+1) ≤ purse K M p y F j b := by
    intro j e l
    revert e
    induction l using Nat.decreasingInduction with
    | self => intro _; rw [g.side,zero_mul,zero_add];simp only [purse,rem_end,le_refl]
    | of_succ j a ih =>
      intro e
      have v := ih (by omega)
      have lt := charge.inc (h.live _ hi _ hb) (h.live _ a _ hb) (h.grows _ _ e a _ hb)
      have q := mul_le_mul_of_nonneg_left lt (g.mass a hb).1
      unfold purse at v ⊢
      rw [rem_next a,rem_next (f:=fun r => rem M
        (fun t => skips y r t*F (p r t)) b) a,rem_next hb]
      unfold skips at q v ⊢
      linarith only [v,q]
  exact tail i le_rfl hi.le

omit h charge in
theorem total (F : ℝ → ℝ) :
    purse K M p y F 0 0 =
      box K M (fun j t => visits y j t * fee F (p j t)) := by
  simp only [purse,rem_zero]
  change box K M (fun j t => skips y j t * F (p j t)) = _
  apply box_eq
  intro j hj t ht
  rw [(g.branches hj ht).2,fee,mul_assoc]

end Plan
#print axioms Plan.column
end
end Prophet58.Race
