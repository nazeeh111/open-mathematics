import Monotone.WeightedCherry
import Monotone.Extremes
import Mathlib.Tactic.Linarith

/-! Logical paths may share a prefix. Sum the prices of distinct
    destinations and account separately for leaves that end early. -/
namespace CubeTree.WeightedCherry
open Finset Tree

variable {I : Type}

def height : Tree I → ℕ
| .leaf _ => 0
| .ask _ l r => 1 + max (height l) (height r)

def price (W : I → ℕ) (x : I → Bool) : Tree I → ℕ
| .leaf _ => 1
| .ask i l r => W i * (if x i then price W x r else price W x l)

def mass (W : I → ℕ) : Tree I → ℕ
| .leaf _ => 1
| .ask i l r => W i * (mass W l + mass W r)

theorem upper (W : I → ℕ) (t : Tree I) :
    mass W t ≤ (height t + 1) * max 1 (charge W t) := by
  have stronger (q : Tree I) :
      mass W q ≤ (height q + 1) * charge W q + (if charge W q = 0 then 1 else 0) := by
    induction q with
    | leaf => simp [mass,charge]
    | ask i l r a b =>
      rw [mass,charge,height]
      let m := max (height l) (height r)
      have aux (x y A B : ℕ)
          (ax : A ≤ (m+1)*x + (if x = 0 then 1 else 0))
          (by' : B ≤ (m+1)*y + (if y = 0 then 1 else 0)) :
          A + B ≤ (1+m+1)*max 1 (x+y) := by
        by_cases e : x+y = 0
        · have ex : x = 0 := by omega
          have ey : y = 0 := by omega
          simp [ex,ey] at ax by' ⊢
          omega
        rw [max_eq_right (by omega : 1 ≤ x+y), show 1+m+1 = (m+1)+1 by omega,
            add_mul, one_mul, mul_add]
        split_ifs at ax by' <;> omega
      have s := aux (charge W l) (charge W r) (mass W l) (mass W r)
        (a.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
          (Nat.add_le_add_right (le_max_left _ _) _)) _))
        (b.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
          (Nat.add_le_add_right (le_max_right _ _) _)) _))
      exact (Nat.mul_le_mul_left (W i) s).trans (by
        rw [mul_left_comm]
        exact Nat.le_add_right _ _)
  have h := stronger t
  by_cases e : charge W t = 0
  · rw [e] at h ⊢
    simp at h ⊢
    omega
  · rw [max_eq_right (by omega : 1 ≤ charge W t)]
    simp [e] at h
    exact h

theorem destinations (W : I → ℕ) (t : Tree I) (X : Finset (I → Bool))
    (inj : Set.InjOn (fun x => t.address x) ↑X) :
    ∑ x ∈ X, price W x t ≤ mass W t := by
  classical
  induction t generalizing X with
  | leaf z =>
    have small : X.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      exact inj hx hy rfl
    simpa [price,mass] using small
  | ask i l r a b =>
    let Z := X.filter (fun x => x i = false)
    let O := X.filter (fun x => x i = true)
    have hz : Set.InjOn (fun x => l.address x) ↑Z := by
      intro x hx y hy e
      obtain ⟨xx,dx⟩ := mem_filter.mp hx
      obtain ⟨yy,dy⟩ := mem_filter.mp hy
      apply inj xx yy
      simp [address,dx,dy,e]
    have ho : Set.InjOn (fun x => r.address x) ↑O := by
      intro x hx y hy e
      obtain ⟨xx,dx⟩ := mem_filter.mp hx
      obtain ⟨yy,dy⟩ := mem_filter.mp hy
      apply inj xx yy
      simp [address,dx,dy,e]
    have h := Nat.mul_le_mul_left (W i) (Nat.add_le_add (a Z hz) (b O ho))
    rw [mass]
    refine le_trans (le_of_eq ?_) h
    unfold Z O
    rw [sum_filter,sum_filter,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro x _
    cases e : x i <;> simp [e,price]

theorem separated (W : I → ℕ) (t : Tree I) (X : Finset (I → Bool))
    (d e P v : ℕ) (inj : Set.InjOn (fun x => t.address x) ↑X)
    (many : 2^d ≤ X.card) (bill : ∀ x ∈ X, P ≤ price W x t)
    (short : height t ≤ 2*d+e) (paid : charge W t ≤ v) (live : 0 < v) :
    2^d * P ≤ (2*d+e+1)*v := by
  calc
    _ ≤ X.card * P := Nat.mul_le_mul_right P many
    _ = ∑ _x ∈ X, P := by simp
    _ ≤ ∑ x ∈ X, price W x t := Finset.sum_le_sum bill
    _ ≤ mass W t := destinations W t X inj
    _ ≤ _ := (upper W t).trans (Nat.mul_le_mul (by omega) (by omega))

end CubeTree.WeightedCherry
