import Direct.CompareCount

/-! Product counting, verification at extreme points and a changing chain. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I]
variable {J : Type} [DecidableEq J] [Fintype J]
variable {L : J → Type} [∀ j, Fintype (L j)]

theorem product_bound {f : Labels I} {K : Bool → ListOf I} (up : Monotone f)
    (ok : ∀ b, closed (phase f b) (K b))
    (rows : ∀ j, L j → Mark I)
    (live : ∀ j r, (rows j r).sound f K)
    (apart : ∀ j r s, r ≠ s → disagree (rows j r) (rows j s))
    {t : DT I} (tree : realizes t f) :
    Fintype.card ((j : J) → L j) ≤ (terms f).card^(Fintype.card J) ∧
    (terms f).card^(Fintype.card J) ≤ t.leaves^(Fintype.card J) := by
  constructor
  · rw [Fintype.card_pi]
    have h : (∏ j, Fintype.card (L j)) ≤ ∏ _j : J, (terms f).card :=
      Finset.prod_le_prod' (fun j _ => chain_bound up ok (rows j) (live j) (apart j))
    simpa only [prod_const,card_univ] using h
  exact Nat.pow_le_pow_left (terms_bound tree) _

def endpoint (p : Finset I) (x : Input I) (b : Bool) :=
  if b then (univ.filter fun i => i ∉ p ∨ x i) else p.filter fun i => x i

theorem forced {f : Labels I} (up : Monotone f) (x y : Input I) (p : Finset I)
    (agree : ∀ i ∈ p, x i = y i)
    (done : f (endpoint p x false) ↔ f (endpoint p x true)) :
    f (univ.filter fun i => y i) ↔ f (endpoint p x false) := by
  constructor
  · intro a
    refine done.mpr (up ?_ a)
    intro i h
    obtain ⟨_,hy⟩ := mem_filter.mp h
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_cases hi : i ∈ p
    · exact .inr ((agree i hi).trans hy)
    exact .inl hi
  apply up
  intro i h
  obtain ⟨hp,hx⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_univ _,(agree i hp).symm.trans hx⟩

omit [Fintype I] [DecidableEq I] in
/-- Change whole groups in sequence. A failed endpoint test gives
a group step at which the labels disagree. -/
theorem locate {α : Type} (xs : List α) (f : Labels I)
    (step : Finset I → α → Finset I) (S : Finset I)
    (diff : ¬(f S ↔ f (xs.foldl step S))) :
    ∃ us a vs, xs = us ++ a::vs ∧
      ¬(f (us.foldl step S) ↔ f (step (us.foldl step S) a)) := by
  induction xs generalizing S with
  | nil => exact (diff Iff.rfl).elim
  | cons a xs ih =>
    by_cases same : f S ↔ f (step S a)
    · obtain ⟨l,x,r,e,p⟩ := ih (step S a) (fun u => diff (same.trans u))
      exact ⟨a::l,x,r,by rw [e];rfl,p⟩
    exact ⟨[],a,xs,rfl,same⟩

end Direct.Compare
