import Prophet58.CoinMoments
import Prophet58.CoinExtremal
import Mathlib.Tactic.Positivity

/-! The maximizing polynomial is a monomial times a binomial. -/
namespace Prophet58.Coin
noncomputable section
open Polynomial Finset

variable {ι : Type} {s : Finset ι} {p : ι → ℝ}

theorem shape {a : ℝ} (H : ∀ i ∈ s, p i = 0 ∨ p i = 1 ∨ p i = a) :
    ∃ j n : ℕ, coins s p = X^j * ber a ^ n ∧ s.sum p = j + n*a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,0,?_⟩
    simp [coins]
  | @insert i s hi ih =>
    obtain ⟨j,n,u,v⟩ := ih (fun k hk => H k (mem_insert_of_mem hk))
    have g : coins (insert i s) p = ber (p i) * coins s p := by
      simp [coins,prod_insert hi]
    rw [g,u,sum_insert hi,v]
    rcases H i (mem_insert_self _ _) with h | h | h
    · exact ⟨j,n,by simp [h,ber]⟩
    · refine ⟨j+1,n,?_,?_⟩
      · rw [h,show ber 1=X by simp [ber],pow_succ',mul_assoc]
      · rw [h,Nat.cast_succ]; ring
    · refine ⟨j,n+1,?_,?_⟩
      · rw [h,pow_succ'];ring
      · rw [h,Nat.cast_succ];ring

theorem coins_data (p : ι → ℝ) (s : Finset ι) :
    mass (coins s p) = 1 ∧ drift (coins s p) = s.sum p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass,drift,count,coins,on_one]
  | @insert i s hi ih =>
    have g : coins (insert i s) p = ber (p i) * coins s p := by
      simp [coins,prod_insert hi]
    rw [g,trial_mass,trial_drift _ ih.1,ih.1,ih.2,sum_insert hi,add_comm (p i)]
    exact ⟨rfl,rfl⟩

theorem reduction (h : ℕ → ℝ) (b : ℕ) (H : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (m : drift (coins s p) = b) :
    ∃ (j r n : ℕ) (a : ℝ), b=j+r ∧ 0 ≤ a ∧ a < 1 ∧ (n:ℝ)*a=r ∧
      expect h (coins s p) ≤ expect h (X^j * ber a ^ n) := by
  have v : p ∈ admissible s b := ⟨H,(coins_data p s).2.symm.trans m⟩
  obtain ⟨q,w⟩ := optimum s h v
  obtain ⟨a,ha,hu,hq⟩ := flat w
  obtain ⟨j,n,u,d⟩ := shape hq
  have e : (b:ℝ)=j+n*a := w.1.2.symm.trans d
  have z : (j:ℝ) ≤ b := by rw [e]; exact le_add_of_nonneg_right (by positivity)
  have J : j ≤ b := Nat.cast_le.mp z
  refine ⟨j,b-j,n,a,(Nat.add_sub_of_le J).symm,ha,hu,?_,?_⟩
  · rw [Nat.cast_sub J]; linarith only [e]
  · rw [← u];exact (w.2 p v).1

end
end Prophet58.Coin
