import Direct.ExplainFill

/-! Deterministically selecting low-intersection positive padding. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1100000

namespace Padding

variable {I E C : Type} [DecidableEq I] [Fintype C] [Nonempty C]

/-- Each previously fixed row uses at most one color in a slot. -/
def cost (Y : Finset E) (old : E → I → Option C)
    (S : Finset I) (f : I → C) : ℕ :=
  ∑ e ∈ Y, 2^(S.filter (fun i => old e i = some (f i))).card

omit [Nonempty C] in
/-- The factor is one plus the reciprocal of the alphabet size.
A missing color on the old row only helps. -/
theorem average (v : Option C) (w : ℕ) :
    (∑ c : C, if v = some c then 2*w else w) ≤ (Fintype.card C + 1)*w := by
  cases v with
  | none =>
    simp only [reduceCtorEq,if_false,sum_const,card_univ,nsmul_eq_mul]
    simp [add_mul]
  | some a =>
    have h (c : C) : (if some a = some c then 2*w else w) =
        w + (if a = c then w else 0) := by
      by_cases e : a = c <;> simp [e,two_mul]
    simp_rw [h]
    simp [sum_add_distrib,add_mul]

theorem choose (Y : Finset E) (old : E → I → Option C) (S : Finset I) :
    ∃ f, (Fintype.card C)^S.card * cost Y old S f ≤
      (Fintype.card C+1)^S.card * Y.card := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨c⟩ := ‹Nonempty C›
    exact ⟨fun _ => c,by simp [cost]⟩
  | @insert i S hi ih =>
    obtain ⟨f,good⟩ := ih
    let g := fun (c : C) (j : I) => if j = i then c else f j
    let w := fun e => (2:ℕ)^(S.filter (fun j => old e j = some (f j))).card
    have slot (c : C) (e : E) :
        (2:ℕ)^((insert i S).filter (fun j => old e j = some (g c j))).card =
          if old e i = some c then 2*w e else w e := by
      have eq : S.filter (fun j => old e j = some (g c j)) =
          S.filter (fun j => old e j = some (f j)) := by
        apply filter_congr
        intro j hj
        have ne : j ≠ i := fun a => hi (a ▸ hj)
        simp [g,ne]
      have miss : i ∉ S.filter (fun j => old e j = some (f j)) := by simp [hi]
      rw [filter_insert,show g c i = c by simp [g],eq]
      by_cases h : old e i = some c <;> simp [h,miss,pow_succ,w,mul_comm]
    have total : (∑ c : C, cost Y old (insert i S) (g c)) ≤
        (Fintype.card C+1) * cost Y old S f := by
      unfold cost
      simp_rw [slot]
      rw [sum_comm,mul_sum]
      exact sum_le_sum fun e _ => average (old e i) (w e)
    obtain ⟨c,_,hc⟩ := exists_min_image univ
      (fun c => cost Y old (insert i S) (g c)) univ_nonempty
    have step : Fintype.card C * cost Y old (insert i S) (g c) ≤
        (Fintype.card C+1) * cost Y old S f := by
      refine le_trans ?_ total
      simpa using sum_le_sum hc
    refine ⟨g c,?_⟩
    rw [card_insert_of_not_mem hi,pow_succ,pow_succ]
    calc
      _ = Fintype.card C ^ S.card * (Fintype.card C * cost Y old (insert i S) (g c)) :=
        mul_assoc _ _ _
      _ ≤ Fintype.card C ^ S.card * ((Fintype.card C+1) * cost Y old S f) :=
        Nat.mul_le_mul_left _ step
      _ = (Fintype.card C+1) * (Fintype.card C ^ S.card * cost Y old S f) := by ring
      _ ≤ (Fintype.card C+1) * ((Fintype.card C+1)^S.card * Y.card) :=
        Nat.mul_le_mul_left _ good
      _ = _ := by ring

end Padding

end Direct.Explain
