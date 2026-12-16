import Direct.Access
import Direct.OracleTree

/-!
For a prescribed uniform table the set of successful extensions is
computable by a finite query program. Selecting an extension and recursing
on the derived oracle only multiplies its query count by two.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Oracle
open Reads

variable {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}

def probe (n d : ℕ) := n * (trials n d * 2)

omit [DecidableEq I] in
theorem inspect (z : Tape I d) :
    Reads (trials (Fintype.card I) d) (fun f => decide (noticed z f)) := by
  let m := trials (Fintype.card I) d
  have h := collect (fun (j : Fin m) (f : Fn I) => f (z j)) (fun j => query (z j)) false
  have k := h.map (fun v => decide (∃ j, v j = true))
  simp only [Fintype.card_fin,mul_one,m] at k
  convert k using 1
  funext f
  simp [noticed]

theorem scan (z : Tape I d) :
    Reads (probe (Fintype.card I) d) (seen z) := by
  let m := trials (Fintype.card I) d
  let v := fun i (f : Fn I) => decide (noticed z (diff f i))
  have r : ∀ i, Reads (m*2) (v i) := by
    intro i
    rw [mul_comm]
    exact (inspect z).difference i
  have h := (collect v r false).map (fun b => univ.filter fun i => b i = true)
  simpa [seen,probe,m,v] using h

def price (n d : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => probe n d + 2*price n d k

theorem price_bound (n d k : ℕ) : price n d k + probe n d = 2^k * probe n d := by
  induction k with
  | zero => simp [price]
  | succ k ih => rw [price,pow_succ]; linarith

theorem obtain_block (z : Tape I d) (k : ℕ) :
    Reads (price (Fintype.card I) d k) (fun f => grow z f k) := by
  induction k with
  | zero => exact only ∅
  | succ k ih =>
    let next := fun (A : Finset I) (f : Fn I) =>
      if h : A.Nonempty then insert h.choose (grow z (diff f h.choose) k) else ∅
    have r : ∀ A, Reads (2*price (Fintype.card I) d k) (next A) := by
      intro A
      by_cases h : A.Nonempty
      · simp only [next,dif_pos h]
        exact (ih.difference h.choose).map (insert h.choose)
      · simp only [next,dif_neg h]
        exact only ∅
    simpa only [next,grow,price] using follow next (scan z) r

theorem obtain_small (z : Tape I d) (k : ℕ) :
    Reads (price (Fintype.card I) d k)
      (fun f => (⟨grow z f k,grow_card z f k⟩ : {S : Finset I // S.card ≤ k})) := by
  let keep := fun S : Finset I =>
    (if h : S.card ≤ k then ⟨S,h⟩ else ⟨∅,by simp⟩ : {S : Finset I // S.card ≤ k})
  have eq : (fun f => keep (grow z f k)) =
      (fun f => (⟨grow z f k,grow_card z f k⟩ : {S : Finset I // S.card ≤ k})) := by
    funext f
    simp only [keep,dif_pos (grow_card z f k)]
  rw [← eq]
  exact (obtain_block z k).map keep

end Direct.Oracle
