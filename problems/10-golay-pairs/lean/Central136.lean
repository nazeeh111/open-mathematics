import SignParity

namespace Central136
open Golay SignParity FromGolay

private theorem sums {α : Type} (xs : List α) (a b c d : α → Int)
    (h : ∀ i ∈ xs, a i+b i=2*(c i+d i)) :
    (xs.map a).sum + (xs.map b).sum = 2*((xs.map c).sum + (xs.map d).sum) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have h0 := h i (by simp)
    have hi := ih (fun i hm => h i (by simp [hm]))
    simp only [List.map_cons,List.sum_cons]; omega

private theorem halfLag (n k : Nat) (x y : Row) (hx : binary n x) (hy : binary n y) :
    corr n k x + corr n k y = 2*(corr n k (leftHalf x y)+corr n k (rightHalf x y)) := by
  apply sums
  intro i h
  have hi := List.mem_range.mp h
  have h0 := hx i (by omega)
  have h1 := hy i (by omega)
  have h2 := hx (i+k) (by omega)
  have h3 := hy (i+k) (by omega)
  rcases h0 with h0|h0 <;> rcases h1 with h1|h1 <;>
    rcases h2 with h2|h2 <;> rcases h3 with h3|h3 <;> simp [leftHalf,rightHalf,h0,h1,h2,h3]

private theorem congrCorr (n k : Nat) (f g : Row) (h : ∀ i, i<n → f i=g i) :
    corr n k f = corr n k g := by
  unfold corr
  congr 1
  apply List.map_congr_left
  intro i hi
  have he := List.mem_range.mp hi
  rw [h i (by omega),h (i+k) (by omega)]

/-- Two independent signings on the same agreement support are complementary. -/
theorem common (n : Nat) (hn : 1<n) (s : Nat)
    (x y : Row) (hx : binary n x) (hy : binary n y) (hc : complementary n x y)
    (hm : ∀ i, i<n → s.testBit i = decide (x i=y i)) :
    ∃ bits, complementary n (sparse s 0 bits) (sparse s n bits) := by
  let p := leftHalf x y
  let q := reflect n (rightHalf x y)
  let bits : Bits := fun i => if i<n then decide (p i = -1) else decide (q (i-n) = -1)
  have hh (i : Nat) (hi : i<n) : sparse s 0 bits i=p i ∧ sparse s n bits i=q i := by
    have mi := mirror_agreement n hn x y hx hy hc i hi
    have h1 : i≤n-1 := by omega
    have hj : n-1-i<n := by omega
    simp only [sparse,bits,Nat.zero_add,hi,if_true,if_neg (show ¬n+i<n by omega),
      Nat.add_sub_cancel_left,hm i hi,p,q,reflect,GolaySelector.intReverse,if_pos h1,leftHalf,rightHalf]
    rcases hx i hi with a|a <;> rcases hy i hi with b|b <;>
      rcases hx (n-1-i) hj with c|c <;> rcases hy (n-1-i) hj with d|d <;>
      simp_all [sign]
  refine ⟨bits,?_⟩
  intro k hk hkn
  rw [congrCorr n k _ p (fun i hi => (hh i hi).1),congrCorr n k _ q (fun i hi => (hh i hi).2)]
  change corr n k (leftHalf x y) + corr n k (reflect n (rightHalf x y))=0
  rw [corr_reflect]
  have h := halfLag n k x y hx hy
  rw [hc k hk hkn] at h; omega

/-- An affine sign contradiction for two independent signings of one support
excludes that support as an agreement mask of a binary Golay pair. -/
theorem no_single (n : Nat) (hn : 1<n) (s : Nat) (ks : List Nat)
    (cert : certified n s s ks=true) (x y : Row) (hx : binary n x) (hy : binary n y)
    (hm : ∀ i, i<n → s.testBit i = decide (x i=y i)) : ¬complementary n x y := by
  intro hc
  obtain ⟨bits,hb⟩ := common n hn s x y hx hy hc hm
  exact rejection n s s ks cert bits hb

/-- First half consists of seventeen copies of the bit pattern 1001
in increasing-index order, second half of seventeen copies of 0110. -/
def central : Nat := 0x6666666666666666699999999999999999
def other : Nat := 0x9999999999999999966666666666666666
def lags : List Nat := [31,32,34,35,37,101]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralCheck : certified 136 central central lags=true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem otherCheck : certified 136 other other lags=true := by decide

theorem nonconstant_central (s : Nat) (hs : s=central ∨ s=other)
    (x y : Row) (hx : binary 136 x) (hy : binary 136 y)
    (hm : ∀ i, i<136 → s.testBit i = decide (x i=y i)) : ¬complementary 136 x y := by
  rcases hs with rfl|rfl
  · exact no_single 136 (by decide) central lags centralCheck x y hx hy hm
  · exact no_single 136 (by decide) other lags otherCheck x y hx hy hm

#print axioms nonconstant_central
end Central136
