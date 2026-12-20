import Prophet58.CoinPolynomial
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination

/-! A two-coordinate exchange for a Bernoulli product. -/
namespace Prophet58.Coin
noncomputable section
open Polynomial Finset

variable {ι : Type} {i j : ι} {s : Finset ι}

def coins (t : Finset ι) (p : ι → ℝ) := ∏ i ∈ t, ber (p i)
def costSq (t : Finset ι) (p : ι → ℝ) := ∑ i ∈ t, p i ^ 2
variable [DecidableEq ι]
def change (p : ι → ℝ) (i j : ι) (a b : ℝ) (l : ι) :=
  if l=i then a else if l=j then b else p l

def contrast (h : ℕ → ℝ) (P : ℝ[X]) :=
  expect (fun i => h (i+1+1)) P - 2 * expect (fun i => h (i+1)) P + expect h P

theorem pair_diff (h : ℕ → ℝ) (P : ℝ[X]) {a b x y : ℝ} (e : a+b=x+y) :
    expect h (ber a*(ber b*P)) - expect h (ber x*(ber y*P)) =
      (a*b-x*y)*contrast h P := by
  simp only [on_trial,contrast]
  linear_combination (expect (fun i => h (i+1)) P - expect h P)*e

theorem split_coins (hi : i ∈ s) (hj : j ∈ s) (ne : j ≠ i) (p : ι → ℝ) :
    coins s p = ber (p i)*(ber (p j)*coins ((s.erase i).erase j) p) ∧
    s.sum p = p i + (p j + ((s.erase i).erase j).sum p) ∧
    costSq s p = p i ^ 2 + (p j ^ 2 + costSq ((s.erase i).erase j) p) := by
  have h := mem_erase.mpr ⟨ne,hj⟩
  unfold coins costSq
  rw [mul_prod_erase _ (fun l => ber (p l)) h,mul_prod_erase _ (fun l => ber (p l)) hi,
    add_sum_erase _ p h,add_sum_erase _ p hi,add_sum_erase _ (fun l => p l ^ 2) h,
    add_sum_erase _ (fun l => p l ^ 2) hi]
  exact ⟨rfl,rfl,rfl⟩

theorem exchange (hi : i ∈ s) (hj : j ∈ s) (ne : j ≠ i)
    (p : ι → ℝ) (h : ℕ → ℝ) {a b : ℝ} (e : a+b=p i+p j) :
    let q := change p i j a b
    s.sum q = s.sum p ∧
    costSq s q - costSq s p = -2*(a*b-p i*p j) ∧
    expect h (coins s q) - expect h (coins s p) =
      (a*b-p i*p j)*contrast h (coins ((s.erase i).erase j) p) := by
  let q := change p i j a b
  let t := (s.erase i).erase j
  have same (l : ι) (hl : l ∈ t) : q l=p l := by
    have k := mem_erase.mp hl
    simp [q,change,k.1,(mem_erase.mp k.2).1]
  have S : t.sum q = t.sum p := sum_congr rfl same
  have C : coins t q = coins t p :=
    prod_congr rfl (fun l h => congrArg ber (same l h))
  have B : costSq t q = costSq t p :=
    sum_congr rfl (fun l h => congrArg (fun v => v^2) (same l h))
  have x : q i=a := by simp [q,change]
  have y : q j=b := by simp [q,change,ne]
  obtain ⟨u,v,w⟩ := split_coins hi hj ne p
  obtain ⟨u',v',w'⟩ := split_coins hi hj ne q
  change s.sum q = _ ∧ costSq s q - _ = _ ∧ expect h (coins s q) - _ = _
  rw [u',v',w',u,v,w,x,y,C,B,S]
  refine ⟨by linarith only [e],?_,pair_diff _ _ e⟩
  linear_combination (a+b+p i+p j)*e

theorem exchange_bounds (p : ι → ℝ) (h : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (i j : ι) {a b : ℝ} (ha : 0 ≤ a) (ua : a ≤ 1) (hb : 0 ≤ b) (ub : b ≤ 1)
    (l : ι) : 0 ≤ change p i j a b l ∧ change p i j a b l ≤ 1 := by
  unfold change
  split_ifs
  · exact ⟨ha,ua⟩
  · exact ⟨hb,ub⟩
  · exact h l

end
end Prophet58.Coin
