import Inert
import BinaryChain
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp

/-! The prime obstruction of Eliahou, Kervaire and Saffari.
The proof uses the integer sign rows and ordinary autocorrelations. -/
namespace InertPrime
open Finset RationalGolay
set_option Elab.async false
set_option maxHeartbeats 750000
noncomputable section

variable {p n : ℕ} [Fact p.Prime] {x y : SignRow}

theorem fermat {a : ZMod p} (ha : a≠0) : a^(p-1)=1 := by
  let t:=Units.mk0 a ha
  have e : t ^ Fintype.card (ZMod p)ˣ = 1 := pow_card_eq_one
  rw [Fintype.card_units,ZMod.card] at e
  calc
    _ = ((t^(p-1) : (ZMod p)ˣ):ZMod p) := by rw [Units.val_pow_eq_pow_val]; rfl
    _ = 1 := by rw [e,Units.val_one]

theorem ns (pr : p%4=3) (a : ZMod p) : a^2≠ -1 := by
  intro h
  have nz : a≠0 := by
    intro he
    rw [he,zero_pow (by decide)] at h
    exact (neg_ne_zero.mpr one_ne_zero) h.symm
  have pf := fermat nz
  rw [show p-1=2*(2*(p/4)+1) by omega,pow_mul,h,pow_succ,pow_mul,
    neg_one_sq,one_pow,one_mul] at pf
  have t : (↑(2:ℕ):ZMod p)=0 := by
    rw [Nat.cast_ofNat,show (2:ZMod p)=1+1 by ring,←eq_neg_iff_add_eq_zero]
    exact pf.symm
  have e:=Nat.le_of_dvd (by decide : 0<2) ((CharP.cast_eq_zero_iff (ZMod p) p _).mp t)
  omega

theorem anisotropic (pr : p%4=3) (a b : ZMod p) (eq : a^2+b^2=0) :
    a=0 ∧ b=0 := by
  by_cases hb:b=0
  · rw [hb,zero_pow (by decide),add_zero] at eq
    rw [sq] at eq
    exact ⟨or_self_iff.mp (mul_eq_zero.mp eq),hb⟩
  exfalso
  apply ns pr (a/b)
  rw [div_pow,div_eq_iff (pow_ne_zero _ hb),neg_one_mul]
  exact eq_neg_of_add_eq_zero_left eq

def rowmod (p n : ℕ) (x : SignRow) (i : ℕ) : ZMod p :=
  if i<n then (x i:ZMod p) else 0

theorem ext_corr (p n : ℕ) [Fact p.Prime] (x : SignRow) (k : ℕ) :
    c n (rowmod p n x) k=(corr n k x:ZMod p) := by
  unfold c corr
  rw [Int.cast_sum]
  symm
  trans ∑ i ∈ range (n-k), rowmod p n x i * rowmod p n x (i+k)
  · apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    simp [rowmod,show i<n by omega,show i+k<n by omega]
  · apply sum_subset (range_mono (by omega))
    intro i _ hi
    rw [mem_range] at hi
    simp [rowmod,show ¬i+k<n by omega]

theorem excluded (g : pair n x y) (hn : 0<n) (pr : p%4=3) : ¬p∣n := by
  intro dv
  have h0 : (n : ZMod p)=0 := (CharP.cast_eq_zero_iff (ZMod p) p _).mpr dv
  have hb (w : SignRow) : bound n (rowmod p n w) := by
    intro i hi
    simp [rowmod,not_lt.mpr hi]
  have eq (k : ℕ) : c n (rowmod p n x) k+c n (rowmod p n y) k=0 := by
    rw [ext_corr,ext_corr]
    by_cases e:k=0
    · simp [e,zero_lag g.1,zero_lag g.2.1,h0]
    by_cases z:k<n
    · rw [←Int.cast_add,g.2.2 k (by omega) z,Int.cast_zero]
    simp [corr,show n-k=0 by omega]
  have h:=first_zero (anisotropic pr) (hb x) (hb y) eq
  rcases g.1 0 hn with e|e <;> simp [rowmod,hn,e] at h

#print axioms excluded
end
end InertPrime
