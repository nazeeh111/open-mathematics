import Direct.FairInput
import Direct.FairCompose

/-!
Exact comparison trees of the asserted average cost. The stronger
invariant tracks the sum of costs separately on each output value.
-/
open Finset UniformBarrier
noncomputable section
namespace Direct.UniformCost
set_option maxHeartbeats 1300000

def flag (b y : Bool) : ℚ := if y = b then 1 else 0

variable {I J : Type}

/-- Exact evaluation, with the same mean cost conditional on either
answer. The direct equations use the entire uniform cube. -/
structure Witness [DecidableEq I] [Fintype I] (f : Input I → Bool) (K : ℚ) where
  tree : UniformBarrier.Tree I
  exactOn (x : Input I) : tree.run x = f x
  fair (b) : 2 * (∑ x, flag b (f x)) = Fintype.card (Input I)
  cheap (b) : (∑ x, flag b (f x) * reads tree x) = K * ∑ x, flag b (f x)

def afterRead (i : I) (l r : UniformBarrier.Tree (I × J)) :
    UniformBarrier.Tree J → UniformBarrier.Tree (I × J)
  | .leaf b => if b then r else l
  | .ask j u v => .ask (i,j) (afterRead i l r u) (afterRead i l r v)

def substitute (g : UniformBarrier.Tree J) :
    UniformBarrier.Tree I → UniformBarrier.Tree (I × J)
  | .leaf b => .leaf b
  | .ask i l r => afterRead i (substitute g l) (substitute g r) g

theorem after_run (i : I) (l r : UniformBarrier.Tree (I × J))
    (u : UniformBarrier.Tree J) (x : Input (I × J)) :
    (afterRead i l r u).run x =
      (if u.run (block x i) then r else l).run x := by
  induction u with
  | leaf b => rfl
  | ask j t v a b =>
    cases e : x (i,j) <;> simp [afterRead,UniformBarrier.Tree.run,e,block,a,b]

theorem after_reads (i : I) (l r : UniformBarrier.Tree (I × J))
    (u : UniformBarrier.Tree J) (x : Input (I × J)) :
    reads (afterRead i l r u) x =
      reads u (block x i) + reads (if u.run (block x i) then r else l) x := by
  induction u with
  | leaf b => simp [afterRead,reads,UniformBarrier.Tree.run]
  | ask j t v a b =>
    cases e : x (i,j) <;>
      simp [afterRead,reads,UniformBarrier.Tree.run,e,block,a,b,add_assoc]

def times [DecidableEq I] (i : I) (z : Input I) : UniformBarrier.Tree I → ℚ
  | .leaf _ => 0
  | .ask j l r => (if i = j then 1 else 0) +
      if z j then times i z r else times i z l

variable [DecidableEq I] [Fintype I]

theorem times_sum (z : Input I) (t : UniformBarrier.Tree I) :
    (∑ i, times i z t) = reads t z := by
  induction t with
  | leaf b => simp [times,reads]
  | ask j l r il ir =>
    cases h : z j <;> simp [times,reads,h,sum_add_distrib,il,ir]

omit [DecidableEq I] [Fintype I] in
theorem sub_run (g : UniformBarrier.Tree J) (t : UniformBarrier.Tree I)
    (x : Input (I × J)) :
    (substitute g t).run x = t.run (fun i => g.run (block x i)) := by
  induction t with
  | leaf b => rfl
  | ask i l r il ir =>
    rw [substitute,after_run,UniformBarrier.Tree.run]
    cases h : g.run (block x i) <;> simp [il,ir]

theorem sub_reads (g : UniformBarrier.Tree J) (t : UniformBarrier.Tree I)
    (x : Input (I × J)) :
    reads (substitute g t) x =
      ∑ i, times i (fun k => g.run (block x k)) t * reads g (block x i) := by
  induction t with
  | leaf b => simp [substitute,reads,times]
  | ask i l r il ir =>
    rw [substitute,after_reads]
    cases h : g.run (block x i) <;>
      simp [times,h,il,ir,add_mul,sum_add_distrib,ite_mul]

def indicator (z y : Input I) : ℚ := ∏ i, flag (z i) (y i)

theorem point_sum (z : Input I) (F : Input I → ℚ) :
    (∑ y, indicator y z * F y) = F z := by
  rw [sum_eq_single z]
  · simp [indicator,flag]
  · intro y _ h
    obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ j, z j = y j from
      fun e => h (funext e).symm)
    rw [show indicator y z = 0 from prod_eq_zero (mem_univ i) (by simp [flag,hi]), zero_mul]
  exact fun h => (h (mem_univ _)).elim

variable [DecidableEq J] [Fintype J]
  {g : Input J → Bool} {f : Input I → Bool} {K L : ℚ}

def obs (g : Input J → Bool) (x : Input (I × J)) : Input I :=
  fun i => g (block x i)

theorem independent (F : I → Input J → ℚ) :
    (∑ x : Input (I × J), ∏ i, F i (block x i)) = ∏ i, ∑ y, F i y := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.curry I J Bool) _ _ fun _ => rfl

namespace Witness
variable (F : Witness f L) (G : Witness g K)

theorem single_mean (G : Witness g K) (b : Bool) :
    (∑ x, flag b (g x)) = (Fintype.card (Input J) : ℚ) / 2 := by
  linarith only [G.fair b]

theorem pattern (G : Witness g K) (v : Input I) :
    (∑ x, indicator v (obs g x)) =
      ((Fintype.card (Input J) : ℚ) / 2)^Fintype.card I := by
  rw [show (∑ x, indicator v (obs g x)) = ∏ i, ∑ y, flag (v i) (g y)
      from independent (fun i y => flag (v i) (g y))]
  simp only [G.single_mean,prod_const,card_univ]

theorem count_weight (G : Witness g K) (w : Input I → ℚ) :
    (∑ x, w (obs g x)) =
      ((Fintype.card (Input J) : ℚ) / 2)^Fintype.card I * ∑ y, w y := by
  calc
    _ = ∑ x, ∑ y, indicator y (obs g x) * w y := by
      exact sum_congr rfl fun x _ => (point_sum (obs g x) w).symm
    _ = _ := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl ?_
      intro y _
      rw [← sum_mul,G.pattern]

theorem pattern_reads (v : Input I) (i : I) :
    (∑ x, indicator v (obs g x) * reads G.tree (block x i)) =
      K * ∑ x, indicator v (obs g x) := by
  let u (j : I) (y : Input J) := flag (v j) (g y)
  let z (j : I) (y : Input J) := u j y * (if j = i then reads G.tree y else 1)
  have first (x : Input (I × J)) :
      indicator v (obs g x) * reads G.tree (block x i) = ∏ j, z j (block x j) := by
    simp only [z,prod_mul_distrib]
    rw [Fintype.prod_eq_single i (f := fun j => if j = i then reads G.tree (block x j) else 1)
      (fun j hj => if_neg hj)]
    simp only [if_true]
    rfl
  have second (j : I) : ∑ y, z j y = (if j = i then K else 1) * ∑ y, u j y := by
    by_cases hj : j = i
    · subst j
      simpa only [z,u,if_true] using G.cheap (v i)
    simp [z,hj]
  simp_rw [first]
  rw [independent z]
  simp_rw [second]
  rw [prod_mul_distrib, Fintype.prod_eq_single i
      (f := fun j => if j = i then K else 1) (fun j hj => if_neg hj),← independent u]
  simp only [if_true]
  rfl

theorem local_reads (w : Input I → ℚ) (i : I) :
    (∑ x, w (obs g x) * reads G.tree (block x i)) =
      K * ∑ x, w (obs g x) := by
  calc
    _ = ∑ x, ∑ y, (indicator y (obs g x) * reads G.tree (block x i)) * w y := by
      refine sum_congr rfl ?_
      intro x _
      conv_lhs => rw [← point_sum (obs g x) w, sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = K * ∑ x, ∑ y, indicator y (obs g x) * w y := by
      rw [sum_comm,sum_comm (f := fun x y => indicator y (obs g x) * w y),mul_sum]
      refine sum_congr rfl ?_
      intro y _
      rw [← sum_mul,G.pattern_reads,← sum_mul,mul_assoc]
    _ = _ := by simp only [point_sum]

theorem eval_cost (w : Input I → ℚ) :
    (∑ x, w (obs g x) * reads (substitute G.tree F.tree) x) =
      K * ∑ x, w (obs g x) * reads F.tree (obs g x) := by
  have reduce (x : Input (I × J)) :
      reads (substitute G.tree F.tree) x =
      ∑ i, times i (obs g x) F.tree * reads G.tree (block x i) := by
    rw [sub_reads]
    simp only [G.exactOn]
    rfl
  conv_lhs => simp only [reduce,mul_sum,← mul_assoc]
  rw [sum_comm]
  have one (i : I) := G.local_reads (fun z => w z * times i z F.tree) i
  simp only [one]
  rw [← mul_sum,sum_comm]
  apply congrArg (K * ·)
  refine sum_congr rfl ?_
  intro x _
  rw [← mul_sum,times_sum]

def comp (F : Witness f L) (G : Witness g K) :
    Witness (compose f g) (K*L) where
  tree := substitute G.tree F.tree
  exactOn x := by
    rw [sub_run]
    simp only [F.exactOn,G.exactOn,compose]
  fair b := by
    change 2*(∑ x, flag b (f (obs g x))) = _
    rw [G.count_weight (fun z => flag b (f z)),mul_left_comm,F.fair]
    have h := G.count_weight (fun _ : Input I => 1)
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at h
    exact h.symm
  cheap b := by
    change (∑ x, flag b (f (obs g x)) * _) = _ * ∑ x, flag b (f (obs g x))
    rw [F.eval_cost G (fun z => flag b (f z)),
        G.count_weight (fun z => flag b (f z) * reads F.tree z),F.cheap,
        G.count_weight (fun z => flag b (f z))]
    ring

theorem average (F : Witness f L) :
    ∑ x, reads F.tree x = L * Fintype.card (Input I) := by
  have e (x : Input I) : flag false (f x) + flag true (f x) = 1 := by
    cases f x <;> simp [flag]
  calc
    _ = ∑ x, (flag false (f x) + flag true (f x)) * reads F.tree x := by
      simp [e]
    _ = _ := by
      simp only [add_mul,sum_add_distrib,F.cheap]
      rw [← mul_add,← sum_add_distrib]
      simp [e]

end Witness
end Direct.UniformCost
