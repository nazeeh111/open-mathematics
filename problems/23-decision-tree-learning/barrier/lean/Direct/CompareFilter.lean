import Direct.CompareLift

/-! The candidate family and a finite guarantee for every large occurrence. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I]

def offered (k M : ℕ) (gate : I → Pattern I → Prop)
    (pick : I → Pattern I → Pattern I) : Family I := fun P =>
  P = ∅ ∨ ∃ j, ∃ B : Pattern I, B.card ≤ k ∧ (∀ b, (j,b) ∉ B) ∧ gate j B ∧
    (∃ x, matchesPins (pick j B) x) ∧ M * 2^(pick j B).card ≤ 2^(Fintype.card I) ∧
    P ⊆ pick j B

omit [DecidableEq I] in
theorem smaller (k M : ℕ) (gate : I → Pattern I → Prop)
    (pick : I → Pattern I → Pattern I) : downward (offered k M gate pick) := by
  intro P Q sub good
  rcases good with rfl | ⟨j,B,num,free,g,ex,n,u⟩
  · exact Or.inl (subset_empty.mp sub)
  exact Or.inr ⟨j,B,num,free,g,ex,n,sub.trans u⟩

theorem exposed {k K M h : ℕ} {t : DT I} {j : I} {A : Pattern I}
    {gate : I → Pattern I → Prop} {pick : I → Pattern I → Pattern I}
    (pos : 0 < M) (margin : M + (Fintype.card I*2)*h ≤ K+1)
    (mult : uses j t ≤ k+1)
    (pass : ∀ B : Pattern I, B.card ≤ k → (∀ b, (j,b) ∉ B) →
      K < (active t j B).card → gate j B)
    (ok : accurate t j h (pick j)) (a : A ∈ prefixes j t)
    (heavy : K < (active t j A).card) : offered k M gate pick A := by
  have rich := margin.trans heavy
  obtain ⟨B,sub,size,eq,incl,cap⟩ := recover a rich ok
  have free (b : Bool) : (j,b) ∉ B := fun z => unasked t a b (sub z)
  have short : B.card ≤ k := by omega
  refine Or.inr ⟨j,B,short,free,pass _ short free (eq.symm ▸ heavy),?_,cap,incl⟩
  have le : (pick j B).card ≤ Fintype.card I*2 := by
    simpa only [Fintype.card_prod,Fintype.card_bool] using card_le_univ (pick j B)
  have r := (Nat.add_le_add_left (Nat.mul_le_mul_right h le) M).trans rich
  rw [← eq] at r
  obtain ⟨x,hx⟩ := card_pos.mp (pos.trans_le (survive (ok _ size free).2 r))
  exact ⟨x,all_kept hx⟩

end Direct.Compare
