import Direct.StableTransfer

/-! Independent statements using the cardinalities of ordinary Boolean
edges and pins. The algorithm is a function of f and public parameters. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace CheckStability

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Func (n : ℕ) := Word n → Bool

variable {n : ℕ}

def weight (f : Func n) (i : Fin n) :=
  (univ.filter fun x => f x ≠ f (Function.update x i (!(x i)))).card

def total (f : Func n) := ∑ i, weight f i

theorem identify (f : Func n) (i : Fin n) :
    weight f i = Direct.Stability.edges f i := by
  rw [weight,card_filter,Direct.Stability.edges,Direct.Stability.ham]
  refine sum_congr rfl ?_
  intro x _
  have same : Function.update x i (!(x i)) = turn i x := by
    funext j
    by_cases e : j = i <;> simp [Function.update,turn,e]
  rw [same]
  by_cases h : f x = f (turn i x) <;> simp [h]

theorem full (f : Func n) : total f = Direct.Stability.mass f :=
  sum_congr rfl fun i _ => identify f i

def Written (d b a : ℕ) (f : Func n) :=
  ∃ T : UniformBarrier.Tree (Fin n), Direct.Stability.build d b a f = some T ∧
    height T ≤ d+a ∧ (∀ x, T.run x = f x) ∧ T.leaves ≤ 2^(d+a)

theorem output (d b a : ℕ) (f : Func n) (r : Direct.Stability.returns d b a f) :
    Written d b a f := by
  obtain ⟨T,h,m,e,size⟩ := r
  exact ⟨T,h,m,congrFun e,size⟩

theorem accepted (d a b m t : ℕ) (f : Func n) (T : UniformBarrier.Tree (Fin n))
    (fits : d+a ≤ n) (cost : height T ≤ d+a) (labels : ∀ x, T.run x = f x)
    (A : Finset (Fin n)) (low : ∀ i ∈ A, m ≤ weight f i)
    (deficit : d*2^n ≤ (A.card+1-2^a)*m + t)
    (small : 2^b*(2^a*t) < 2^n) (pos : 1 ≤ b) (cap : b ≤ d) :
    Written d b a f := by
  apply output
  have card : Fintype.card (Input (Fin n)) = 2^n := by simp [Input,Fintype.card_fun]
  refine Direct.Stability.minimum_learn ?_ ⟨T,cost,funext labels⟩ A m t b ?_
    (by rw [card]; exact deficit) (by rw [card]; exact small) pos cap
  · simpa using fits
  intro i hi
  rw [← identify]
  exact low i hi

theorem total_result (d b t : ℕ) (f : Func n) (T : UniformBarrier.Tree (Fin n))
    (fits : d ≤ n) (cost : height T ≤ d) (labels : ∀ x, T.run x = f x)
    (deficit : d*2^n ≤ total f + t)
    (small : 2^b*t < 2^n) (pos : 1 ≤ b) (cap : b ≤ d) :
    Written d b 0 f := by
  apply output
  have card : Fintype.card (Input (Fin n)) = 2^n := by simp [Input,Fintype.card_fun]
  refine Direct.Stability.total_learn ?_ ⟨T,cost,funext labels⟩ t b
    (by rw [card,← full]; exact deficit) (by rw [card]; exact small) pos cap
  simpa using fits

theorem pins (d k : ℕ) (f : Func n) (T : UniformBarrier.Tree (Fin n))
    (cost : height T ≤ d) (labels : ∀ x, T.run x = f x)
    (high : d*2^n ≤ total f + k*2^n) :
    (∀ x, (Direct.Stability.explain d k f x).card ≤ d) ∧
    2*2^n ≤ 3*(univ.filter fun x : Word n =>
      ∀ y : Word n, (∀ i ∈ Direct.Stability.explain d k f x, y i = x i) →
        f y = f x).card := by
  have card : Fintype.card (Input (Fin n)) = 2^n := by simp [Input,Fintype.card_fun]
  refine ⟨Direct.Stability.short d k f,?_⟩
  have w := Direct.Stability.local_success (f := f) (d := d) (k := k)
    ⟨T,cost,funext labels⟩ (by rw [card,← full]; exact high)
  rw [card] at w
  refine w.trans (Nat.mul_le_mul_left 3 (card_le_card ?_))
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩


theorem simulate {n m : ℕ} (S : Type) (r : Word n → Direct.Stability.Route (Fin m))
    (Q : Program (Fin n) S) :
    ∃ P : Program (Fin m) S, P.cost ≤ Q.cost ∧
      ∀ f : Func m, P.run f = Q.run (fun x => Direct.Stability.askOnce f (r x)) :=
  ⟨_,Direct.Stability.redirect_cost r Q,Direct.Stability.answers r Q⟩

theorem conditional (S : Finset (Fin n)) (v : Word n) (f g : Func n) :
    (univ.filter fun x : Word n =>
      let y : Word n := fun i => if i ∈ S then v i else x i
      f y ≠ g y).card ≤ (univ.filter fun x => f x ≠ g x).card * 2^S.card := by
  have h := Direct.Stability.freeze S v f g
  rw [Direct.Stability.ham_card, Direct.Stability.ham_card] at h
  exact h

#print axioms simulate
#print axioms conditional
#print axioms Direct.Stability.loss
#print axioms accepted
#print axioms total_result
#print axioms pins
#print axioms Direct.Stability.stable
#print axioms Direct.Stability.apart
#print axioms Direct.Stability.force_prefix
#print axioms Direct.Stability.tails
#print axioms Direct.Stability.recognized
#print axioms Direct.Stability.find_prefix
#print axioms Direct.Stability.build_safe
#print axioms Direct.Stability.minimum_learn
#print axioms Direct.Stability.total_learn
#print axioms Direct.Stability.local_success

end CheckStability
