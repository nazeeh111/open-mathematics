import Regular164
import FactorSplit

/-! Reduction of length 164 to descent and 22 explicitly listed
factor cases, including the two bounded quotient polynomials. -/

open Polynomial Golay GolaySelector FromGolay ReciprocalSelector HalfDescent
open BinaryFactors ValuationCases NormalizedPair FactorSplit Regular164

namespace Search164
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 3800000
local notation "F" => ZMod 2

def cases164 : List (ℕ × ℕ × ℕ) := [
  (1,4,1),(1,4,2),(2,3,1),(2,3,2),(3,2,1),(3,2,2),(4,1,1),(4,1,2),
  (2,4,1),(2,4,2),(3,3,1),(3,3,2),(4,2,1),(4,2,2),
  (3,4,1),(3,4,2),(4,3,1),(4,3,2),
  (0,4,2),(1,3,2),(3,1,2),(4,0,2)]

private theorem classify : ∀ i j : Fin 5, ∀ k : Fin 3,
    1≤k.val → (4 < i.val + j.val ∨ (4=i.val+j.val ∧ k.val=2)) →
    (i.val=2 ∧ j.val=2) ∨ (i.val=4 ∧ j.val=4) ∨ (i.val,j.val,k.val) ∈ cases164 := by
  decide +kernel

private theorem small (h : F[X]) (degree : h.natDegree ≤ 1)
    (c : h.coeff 0=1) (e : eval 1 h=1) : h=1 := by
  have d : h.natDegree=0 ∨ h.natDegree=1 := by omega
  rcases d with l|l
  · rw [eq_C_of_natDegree_eq_zero l,c,map_one]
  · have ex := h.as_sum_range_C_mul_X_pow
    rw [l,Finset.sum_range_succ,Finset.sum_range_one,c,map_one,pow_zero,one_mul,pow_one] at ex
    have ev := congrArg (eval (1:F)) ex
    rw [e,eval_add,eval_one,eval_mul,eval_X,eval_C,mul_one] at ev
    have q : h.coeff 1=0 := by
      apply add_left_cancel (a:=(1:F))
      rw [add_zero,←ev]
    simpa [q] using ex

private theorem full_block {a b u : ℕ} {x h : F[X]}
    (a4 : a=4) (b4 : b=4) (u1 : 1≤u) (u2 : u≤2)
    (eq : x=block a b u*h) (q : FactorSplit.Quotient (block (4-a) (4-b) (3-u)) h) :
    Run x := by
  subst a; subst b
  have dh := q.degree
  rw [block_degree] at dh
  have one := small h (by omega) q.endpoint q.odd
  rw [eq,one,mul_one]
  have e := blocks (a:=4) (b:=4) (u:=u) le_rfl le_rfl (by omega)
  have cases : u=1 ∨ u=2 := by omega
  rcases cases with rfl|rfl
  · refine ⟨2,.inr (.inl rfl),?_⟩
    have z : (2:F[X])=0 := by
      have h₂ := congrArg (C : F →+* F[X]) (show (2:F)=0 by decide +kernel)
      rw [map_ofNat,map_zero] at h₂
      exact h₂
    have d : block (4-4) (4-4) (3-1)=1+X^2 := by
      change block 0 0 2=_
      simp only [block,t,pow_zero,mul_one,add_sq,one_pow,z,zero_mul,add_zero]
    rw [d] at e
    exact e
  · exact ⟨1,.inl rfl,by simpa [block,t] using e⟩

private theorem sq {x : F[X]} (l : Order left x 2) (r : Order right x 2) :
    Full 41^2 ∣ x := by
  have d := divides (u:=0) (by simp : t^0 ∣ x) l.1 r.1
  rw [←BinaryFactors.split,mul_pow]
  simpa [block] using d

def common (r s : Row) := Low 164 (fun i =>
  agree 164 r s i && agree 164 r (FromGolay.reflect 164 s) i)

structure Candidate (r s : Row) (a b u : ℕ) (h k : F[X]) : Prop where
  original : Pair 164 r s
  initial : r 0=s 0 ∧ r 0=s 163
  nonregular : ¬Run (A 164 r s) ∧ ¬Run (B 164 r s)
  table : (a,b,u) ∈ cases164
  orders : Pattern (A 164 r s) (B 164 r s) a b u
  first : A 164 r s=block a b u*h
  second : B 164 r s=block (4-a) (4-b) (3-u)*k
  reflected_h : FactorSplit.Quotient (block (4-a) (4-b) (3-u)) h
  reflected_k : FactorSplit.Quotient (block a b u) k
  system : h*k=common r s

theorem reduction (r s : Row) (hr : binary 164 r) (hs : binary 164 s)
    (hc : complementary 164 r s) :
    descends ∨ ∃ x y a b u h k, Candidate x y a b u h k := by
  have pair : Pair 164 r s := ⟨hr,hs,hc⟩
  obtain ⟨x,y,g,h0,h1,a,b,u,pat,tie⟩ := pair.normalized164
  by_cases reg : Run (A 164 x y)
  · exact .inl (shorten g reg)
  by_cases reg' : Run (B 164 x y)
  · exact .inl (shorten g.rev reg')
  have pq := pat
  rcases pq with ⟨u1,u2,a4,b4,ot,ot',ol,ol',orr,orr'⟩
  have j := blocks a4 b4 (show u≤3 by omega)
  obtain ⟨h,eh⟩ := divides ot.1 ol.1 orr.1
  obtain ⟨k,ek⟩ := divides ot'.1 ol'.1 orr'.1
  have start : x 0=FromGolay.reflect 164 y 0 := by simpa [FromGolay.reflect,intReverse] using h1
  have qh := FactorSplit.extract ot ol orr eh (nonzero _ _ _) j
      (constant_bit (by decide) h0) (degree (by decide) g h0) (mirror (by decide) g)
  have qk := FactorSplit.extract ot' ol' orr' ek (nonzero _ _ _) ((mul_comm _ _).trans j)
      (constant_bit (by decide) start) (degree (by decide) g.rev start) (mirror (by decide) g.rev)
  have two : ∀ z : F, z=0 ∨ z=1 := by decide +kernel
  have prod : A 164 x y*B 164 x y=Full 164*common x y :=
    product_masks two (by decide) x y g.first g.second g.lags
  have cases := classify ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨u,by omega⟩ u1 tie
  change (a=2 ∧ b=2) ∨ (a=4 ∧ b=4) ∨ (a,b,u) ∈ cases164 at cases
  rcases cases with ⟨rfl,rfl⟩|⟨p,q⟩|good
  · obtain ⟨i,j',hi,hj,lag⟩ := common_square (m:=41) (by decide) x y
      g.first g.second g.lags (sq ol orr) (sq ol' orr')
    exact .inl ⟨i,j',hi,hj,lag⟩
  · exact False.elim (reg (full_block p q u1 u2 eh qh))
  · exact .inr ⟨x,y,a,b,u,h,k,g,⟨h0,h1⟩,⟨reg,reg'⟩,good,pat,eh,ek,qh,qk,
                quotient_product eh ek j prod⟩

#print axioms reduction
end
end Search164
