import Legendre

/-! An explicit solution of the length-111 relaxation.
The low digit of each base-four integer is the entry at position zero.
Digit d records letter 2d-3.  All computation uses kernel reduction. -/
namespace Legendre.Sharp
open Finset
set_option maxRecDepth 24000
set_option maxHeartbeats 25000000
abbrev N := ZMod 111

def leftCode : ℕ := 3965038631799186618387115719040189125961977787783820041715776529765
def rightCode : ℕ := 4115147138252975423023116033343078627540776367474717153282035111209
def tableCode : ℕ := 2715323596190204246015485989687759346351822676484399983916500862733175021417660952200817912810797825579015328599046459151088668377706272230717334811050124321346368169049482786093158561080486424827699298048336927477569939742934830834136729939787637107712195632994366362969388093424018108801941079459649
def dig (a i : ℕ) := (a / 4^i) % 4
def entry (a : ℕ) (i : N) : ℤ := 2 * (dig a i.val : ℤ) - 3
def tally (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally f n + f n

theorem tally_spec (f : ℕ → ℕ) (n : ℕ) : tally f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally, ih, sum_range_succ]

theorem sum_eq (f : ℕ → ℕ) : (tally f 111 : ℤ) = ∑ i : N, (f i.val : ℤ) := by
  rw [tally_spec, Nat.cast_sum]
  refine sum_bij' (fun i _ => (i : N)) (fun i _ => i.val)
    (by simp) (fun i _ => mem_range.mpr i.val_lt) ?_ ?_ ?_
  · intro i hi
    change (i : N).val = i
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hi)]
  · intro i _
    exact ZMod.natCast_zmod_val i
  · intro i hi
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hi)]

def ac (a s : ℕ) : ℕ := tally (fun i => dig a i * dig a ((i+s)%111)) 111
def tab (s : ℕ) : ℕ := tableCode / 512^s % 512

theorem eligible (a : ℕ) (i : N) :
    entry a i = -3 ∨ entry a i = -1 ∨ entry a i = 1 ∨ entry a i = 3 := by
  unfold entry
  have h : dig a i.val < 4 := Nat.mod_lt _ (by decide)
  omega

theorem totals : tally (dig leftCode) 111 = 167 ∧ tally (dig rightCode) 111 = 167 := by
  decide

theorem total {a : ℕ} (h : tally (dig a) 111 = 167) :
    ∑ i, entry a i = 1 := by
  have h₁ := sum_eq (dig a)
  rw [h] at h₁
  simp only [entry, sum_sub_distrib, ← mul_sum, ← h₁, sum_const, card_univ, ZMod.card,
     nsmul_eq_mul]
  norm_num

theorem identity {a : ℕ} (h : tally (dig a) 111 = 167) (s : N) :
    corr (entry a) s = 4*(ac a s.val : ℤ) - 1005 := by
  let f : N → ℤ := fun i => dig a i.val
  have ha : ∑ i, f i = 167 := by
    change ∑ i : N, (dig a i.val : ℤ) = 167
    rw [← sum_eq, h]
    norm_num
  have hb : ∑ i, f (i+s) = 167 := (Equiv.sum_comp (Equiv.addRight s) f).trans ha
  have hc : (ac a s.val : ℤ) = ∑ i, f i * f (i+s) := by
    unfold ac
    rw [sum_eq]
    apply sum_congr rfl
    intro i _
    simp only [f, Nat.cast_mul, ZMod.val_add]
  have h₀ : corr (entry a) s =
      ∑ i, (4*(f i*f (i+s)) - 6*f i - 6*f (i+s) + 9) := by
    apply sum_congr rfl
    intro i _
    dsimp [entry, f]
    ring
  rw [h₀, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum,
      ← mul_sum, ← mul_sum, ha, hb, ← hc]
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  ring

def validAt (s : ℕ) : Prop :=
  ac leftCode s = tab s ∧ ac rightCode s + tab s = (if s = 0 then 668 else 501)
instance (s : ℕ) : Decidable (validAt s) := by unfold validAt; infer_instance

theorem checked : (List.range 111).all (fun s => decide (validAt s)) = true := by
  decide +kernel

theorem witness : Relaxation (entry leftCode) (entry rightCode) := by
  refine ⟨?_, ?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with h | h
    · subst a
      exact ⟨total totals.1, eligible _⟩
    · rw [List.mem_singleton.mp h]
      exact ⟨total totals.2, eligible _⟩
  · intro s
    have hs : validAt s.val :=
      of_decide_eq_true (List.all_eq_true.mp checked s.val (List.mem_range.mpr s.val_lt))
    obtain ⟨h₁,h₂⟩ := hs
    rw [identity totals.1, identity totals.2, h₁]
    have hz : s.val = 0 ↔ s = 0 := by simp
    simp only [hz] at h₂
    split_ifs at * <;> omega

theorem left_corr (s : N) : corr (entry leftCode) s = 4*(tab s.val : ℤ) - 1005 := by
  have hs : validAt s.val :=
    of_decide_eq_true (List.all_eq_true.mp checked s.val (List.mem_range.mpr s.val_lt))
  rw [identity totals.1, hs.1]

def lag (t d : ℕ) : N := ↑(37*t + 75*d)
def predicted (d : ℕ) : ℤ :=
  if d = 0 then 64 else if d^12 % 37 = 1 then -13 else if d^12 % 37 = 26 then 6 else 2
def signature (d : ℕ) : Prop :=
  tab (lag 1 d).val = tab (lag 2 d).val ∧
  (tab (lag 0 d).val : ℤ) - (tab (lag 1 d).val : ℤ) = predicted d
instance (d : ℕ) : Decidable (signature d) := by unfold signature; infer_instance

theorem subtable : (List.range 37).all (fun d => decide (signature d)) = true := by
  decide +kernel

theorem cubic_lags (d : ℕ) (hd : d < 37) :
    corr (entry leftCode) (lag 1 d) = corr (entry leftCode) (lag 2 d) ∧
    corr (entry leftCode) (lag 0 d) - corr (entry leftCode) (lag 1 d) = 4 * predicted d := by
  have h : signature d :=
    of_decide_eq_true (List.all_eq_true.mp subtable d (List.mem_range.mpr hd))
  have h₁ := h.1
  have h₂ := h.2
  simp only [left_corr]
  omega

end Legendre.Sharp
