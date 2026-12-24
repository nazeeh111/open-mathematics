import Direct.TollDirectional
import Direct.TollHit

/-! From prices at singleton intersections of actual minimal certificates to the directional bound. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {q : Fb J} {f : Fb I} {S : J → Finset I} {g : J → Fb I}
    {k t : ℕ} {a : Finset J → ℕ} {A : Finset J}

def guarantees (q : Fb J) (A : Finset J) : Prop :=
  ∀ y : Input J, (∀ j ∈ A, y j = true) → q y = true

def positiveTerm (q : Fb J) (A : Finset J) : Prop :=
  guarantees q A ∧ ∀ B ⊆ A, guarantees q B → A ⊆ B

def localPrices (q : Fb J) (a : Finset J → ℕ) (t : ℕ) : Prop :=
  ∀ A, positiveTerm q A → ∃ w : J → ℕ, (∑ j ∈ A, w j ≤ t) ∧
    ∀ N ∈ zeros q, ∀ i : J, A ∩ N = {i} → a N ≤ w i

omit [DecidableEq J] in
theorem find_term (inc : increasing q) {x : Input J} (hx : q x = true) :
    ∃ A, positiveTerm q A ∧ witnesses q x A := by
  let L := univ.filter (fun j => x j = true)
  have yes : guarantees q L :=
    fun y hy => inc x y (fun j e => hy j (mem_filter.mpr ⟨mem_univ _,e⟩)) hx
  let C := L.powerset.filter (guarantees q)
  have start : C.Nonempty := ⟨L,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,yes⟩⟩
  obtain ⟨A,b,small⟩ := exists_min_image C Finset.card start
  obtain ⟨c,main⟩ := mem_filter.mp b
  have sub := mem_powerset.mp c
  refine ⟨A,⟨main,?_⟩,fun j h => (mem_filter.mp (sub h)).2,main⟩
  intro B d ok
  have hit : B ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (d.trans sub),ok⟩
  rw [eq_of_subset_of_card_le d (small _ hit)]

def onZeros (q : Fb J) (a : Finset J → ℕ) (N : Finset J) :=
  if N ∈ zeros q then a N else 0

theorem localPrices.fits (inc : increasing q) (h : localPrices q a t) :
    capacity q (onZeros q a) t := by
  intro x hx
  obtain ⟨M,e,p⟩ := find_term inc hx
  obtain ⟨w,b,ok⟩ := h _ e
  refine ⟨M,w,p,?_,b⟩
  intro N i hit
  by_cases yes : N ∈ zeros q
  · rw [onZeros,if_pos yes]
    exact ok N yes i hit
  simp [onZeros,yes]

theorem Frame.local_bound (d : Frame S g q f k) (L : localPrices q a t) :
    (∑ N ∈ zeros q, (∏ i ∈ N, U false (g i)) * a N) ≤ t * U false f := by
  refine le_trans (le_of_eq ?_) (d.prices (L.fits d.up))
  refine sum_congr rfl fun N h => ?_
  rw [onZeros,if_pos h]
  rfl

omit [Fintype J] in
theorem positiveTerm.small (inc : increasing q) (s : short q k)
    (p : positiveTerm q A) : A.card ≤ k := by
  have hi : q (forces A ∅) = true :=
    p.1 _ (by intro j hj;simp [forces,hj])
  obtain ⟨C,size,ok⟩ := s _ hi
  have r : guarantees q (A ∩ C) := by
    intro y hy
    have v : q (forces (A ∩ C) ∅) = true := by
      apply ok
      intro j hj
      simp [forces,hj]
    exact inc _ _ (fun j h => hy j (by simpa [forces] using h)) v
  have e := p.2 _ inter_subset_left r
  exact (card_le_card (e.trans inter_subset_right)).trans size

theorem Frame.improved (d : Frame S g q f k) :
    budget q (costs g) ≤ k * U false f := by
  have h : localPrices q (fun _ => 1) k := by
    intro A good
    refine ⟨fun _ => 1,?_,fun _ _ _ _ => le_rfl⟩
    simpa using positiveTerm.small d.up d.small good
  have u := d.local_bound h
  simp only [Nat.mul_one] at u
  exact u

end Direct.Toll
