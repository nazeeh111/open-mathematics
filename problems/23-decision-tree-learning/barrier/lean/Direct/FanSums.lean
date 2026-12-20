import Direct.FanFace

/-! Realizing the side tests for conjunction blocks after passing to the local orientation. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fan
set_option maxHeartbeats 265000

theorem add_zeroes (c k : ℕ) (xs : List ℂ) (n : ℕ) :
    gap c k (List.replicate n 0 ++ xs) = gap c k xs := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.cons_append,gap_cons]; simp [ih]

theorem add_ones (c k : ℕ) (xs : List ℂ) (n : ℕ) :
    gap c (k+n) (List.replicate n 1 ++ xs) = gap c k xs := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,gap_cons,k.add_succ,Nat.succ_sub_one]
    simpa only [sub_self,zero_mul,one_mul,zero_add] using ih

theorem and_square (r : ℕ) :
    ‖1 - pass 1 (List.replicate r (tip^2))‖^2 = 3^r := by
  induction r with
  | zero => simp [pass]
  | succ r ih =>
    rw [List.replicate_succ,pass_cons,show 1 - 1 = 0 by rfl,pass]
    have f := fun x : ℂ => show 1-((1-tip^2)*x+tip^2*1) =
        (1-tip^2)*(1-x) from by ring
    rw [f,norm_mul,mul_pow,ih,tip_cost,pow_succ,mul_comm]

theorem conjunction_probe (r t q a : ℕ) (hr : r ≤ a) :
    cube (q+t+r) a (List.replicate q 1 ++ (List.replicate t 0 ++
      List.replicate r (tip^2))) := by
  refine ⟨by simp [Nat.add_assoc], List.replicate q 1 ++ List.replicate t 0,
    List.replicate r (tip^2),by rw [List.append_assoc],by simpa using hr,?_,?_⟩
  · intro x hx
    obtain y|y := List.mem_append.mp hx
    · exact .inr (.inl (List.mem_replicate.mp y).2)
    exact .inl (List.mem_replicate.mp y).2
  intro x hx
  exact (List.mem_replicate.mp hx).2

end Direct.Fan
