import Direct.SweepLift

/-! A small set of possible additions leaves few hidden controls outside. -/

open Finset Direct.Address
open scoped Classical
noncomputable section
namespace Direct.Sweep

variable {I : Type} {f : Finset I → Prop} {P Q U V R S C A B : Finset I}

variable {b L : ℕ} {T H : Finset I}

/-- A word is live if it still has both answers on its data. -/
def Room (f : Finset I → Prop) (C : Finset I) (b L : ℕ) : Prop :=
  ∀ R ⊆ C, Live f C R → ∀ T ⊆ C \ R,
    (∀ X ⊆ T, X.card ≤ b → Live f C (R ∪ X)) → T.card ≤ L

theorem room_patch (h : Room f C b L) (a : A ⊆ C) (m : H ⊆ A) :
    Room (patch f A H) (C \ A) b L := by
  intro R sub live T t good
  have up : R ⊆ C := sub.trans sdiff_subset
  apply h _ (union_subset (m.trans a) up) (lift_live sub live) T
  · intro i v
    obtain ⟨p,q⟩ := mem_sdiff.mp (t v)
    obtain ⟨x,y⟩ := mem_sdiff.mp p
    exact mem_sdiff.mpr ⟨x, fun z => q ((mem_union.mp z).resolve_left fun u => y (m u))⟩
  · intro X s small
    rw [union_assoc]
    exact lift_live (union_subset sub (s.trans (t.trans sdiff_subset))) (good X s small)

def near (f : Finset I → Prop) (P : Finset I) (b : ℕ) (i : I) : Prop :=
  ∃ Q : Finset I, Prime f Q ∧ i ∈ Q \ P ∧ (Q \ P).card ≤ b

def moves [Fintype I] (f : Finset I → Prop) (P : Finset I) (b : ℕ) : Finset I :=
  univ.filter (near f P b)

theorem outside_live [Fintype I] (inc : Monotone f) (p : Prime f P)
    (mix : ¬P ⊆ C) (t : T ⊆ C \ (P ∪ moves f P b)) (small : T.card ≤ b) :
    Live f C ((P ∩ C) ∪ T) := by
  apply live_of inc p.1 subset_union_left
  intro bad
  obtain ⟨Q,s,q⟩ := shrink bad
  have added : Q \ P ⊆ T := by
    intro i u
    obtain ⟨x,y⟩ := mem_sdiff.mp u
    exact (mem_union.mp (s x)).resolve_left fun z => y (mem_inter.mp z).1
  have inside : Q ⊆ P := by
    intro i hi
    by_contra ni
    have d := mem_sdiff.mpr ⟨hi,ni⟩
    have n := (mem_sdiff.mp (t (added d))).2
    apply n
    refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,Q,q,d,?_⟩)
    exact (card_le_card added).trans small
  have c : Q ⊆ C := s.trans (union_subset inter_subset_right (t.trans sdiff_subset))
  rw [p.2 _ inside q.1] at c
  exact mix c

theorem few_outside [Fintype I] (inc : Monotone f) (p : Prime f P)
    (mix : ¬P ⊆ C) (h : Room f C b L) :
    (C \ (P ∪ moves f P b)).card ≤ L := by
  apply h _ inter_subset_right (prime_live inc p mix)
  · intro i hi
    obtain ⟨a,n⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨a, fun z => n (mem_union_left _ (mem_inter.mp z).1)⟩
  · intro X x m
    exact outside_live inc p mix x m

/-- When a move between primes enters a new name without changing
the control word, that name must be active there. -/
theorem unchanged {i : I} (q : Prime f Q) (a : i ∈ Q \ P)
    (e : P ∩ C = Q ∩ C) : Essential f C (P ∩ C) i := by
  obtain ⟨m,n⟩ := mem_sdiff.mp a
  have d : i ∉ C := by
    intro ic
    have u : i ∈ Q ∩ C := mem_inter.mpr ⟨m,ic⟩
    rw [← e] at u
    exact n (mem_inter.mp u).1
  rw [e]
  exact prime_uses q m d

end Direct.Sweep
