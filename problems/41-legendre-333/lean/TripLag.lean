import TripTransform

/-! Extracting the equations used by the parity argument from every lag. -/
namespace Legendre.Trip
open Finset Eis
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

def Full (a b : SignWord) : Prop :=
  signs a ∧ signs b ∧ ∀ i, corr a i + corr b i = (if i=0 then 668 else 0) - 2

theorem of_pair {a b : SignWord} (h : IsPair a b) : Full a b :=
  ⟨fun i => (h.1 i).1, fun i => (h.1 i).2, fun i => pair_corr h i⟩

theorem split_corr {a b : SignWord} (h : Full a b) (r : N) (s : C) :
    pack (corr a) r s + pack (corr b) r s =
       raw (if r=0 ∧ s=0 then 668 else 0)
         (if r+3=0 ∧ s=0 then 668 else 0) (if r+6=0 ∧ s=0 then 668 else 0) := by
  have c (t : N) : corr a (loc t s) + corr b (loc t s) =
      (if t=0 ∧ s=0 then 668 else 0)-2 := by simp only [h.2.2,loc_zero]
  ext <;> simp only [pack,raw,add_re,add_im] <;> linarith [c r,c (r+3),c (r+6)]

def budget (a : SignWord) : R := powR (part a 0)+powR (part a 1)+powR (part a (-1))

theorem budget_val {a : SignWord} (ha : signs a) (s : C) :
    pack (corr a) 0 s = 4*budget a s := by
  have f (t : N) : slot a t t s=powR (part a t) s := by rw [slot,powR,mul_comm]
  rw [pack_blocks ha]
  simp only [add_zero,f,budget,coeff_add]

theorem cancel_four (x y : I) (h : 4*x=4*y) : x=y := by
  have u := congrArg Eis.re h
  have v := congrArg Eis.im h
  simp only [mul_re,mul_im,num_im,num_re] at u v
  ext <;> linarith

theorem full_budget {a b : SignWord} (h : Full a b) : budget a + budget b=167 := by
  ext s : 1
  have v := split_corr h 0 s
  rw [budget_val h.1, budget_val h.2.1, ← mul_add] at v
  rw [coeff_add,coeff_num]
  apply cancel_four
  rw [v]
  by_cases l : s=0
  · subst s; decide
  · simp only [l,and_false,if_false]
    decide

def edge (a : SignWord) (s : C) : I :=
  slot a 0 1 s + (rho:I)^2 * slot a 1 (-1) s + slot a (-1) 0 s

theorem edge_val {a : SignWord} (ha : signs a) (s : C) :
    pack (corr a) 1 s = 4*edge a s := by
  rw [pack_blocks ha,show (1:N)+1=2 by decide,slot_shift _ ha,neg_add_cancel]
  rfl

theorem full_edge {a b : SignWord} (h : Full a b) (s : C) : edge a s+edge b s=0 := by
  have q := split_corr h 1 s
  rw [edge_val h.1,edge_val h.2.1,← mul_add] at q
  apply cancel_four
  rw [q]
  rw [if_neg (fun v => (by decide : (1:N)≠0) v.1),
    if_neg (fun v => (by decide : (1:N)+3≠0) v.1),
    if_neg (fun v => (by decide : (1:N)+6≠0) v.1)]
  decide

theorem both_frozen {a b : SignWord} (h : Full a b)
    (same : part a 1 = part b 1) (opp : part b 1= -part a 1) : False := by
  have z : part a 1=0 := by
    apply nat_cancel 2 (by decide)
    change (2:R)*_=2*0
    linear_combination same + opp
  have z' := same.symm.trans z
  have bound (x : SignWord) (hx : signs x) (hz : part x 1=0) :
      ((budget x) 0).re ≤ 74 := by
    have e : en (part x 1) = 0 := by simp [hz,en,normE]
    simp only [budget,coeff_add,add_re,pow_coeff,e]
    linarith [en_le (word_ok hx 0),en_le (word_ok hx (-1))]
  have w := congrArg (fun x : R => (x 0).re) (full_budget h)
  simp only [coeff_add,add_re,coeff_num,if_true,num_re] at w
  linarith [bound a h.1 z,bound b h.2.1 z']

theorem distinct_frozen {a b : SignWord} (h : Full a b)
    (same : part a 1 = part b 1) (opp : part b (-1)= -part a (-1)) : False := by
  apply no_channels (word_ok h.1 0) (word_ok h.2.1 0) (word_ok h.1 1) (word_ok h.1 (-1))
  · have f := full_budget h
    unfold budget at f
    rw [← same,opp,pow_neg] at f
    linear_combination f
  · ext s : 1
    have f := full_edge h s
    simp only [edge,slot,← same,opp,map_neg, mul_neg, neg_mul, coeff_neg] at f
    rw [map_add,add_mul,sub_mul,coeff_add,coeff_add,coeff_sub,coeff_zero,
      mul_comm (part a 0),mul_comm (part b 0)]
    linear_combination f

end
end Legendre.Trip
