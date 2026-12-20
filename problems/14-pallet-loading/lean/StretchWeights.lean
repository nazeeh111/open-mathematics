import BarBound

/-! Periodic weights with prescribed class totals. Only a class that
increases needs a residue on which the corresponding addend vanishes. -/
namespace PalletLoading.Grids
open Finset Lines

variable {a b d E r t W U : ℕ}

def Growth (a E x y : ℕ) : Prop :=
  x ≤ y ∧ x%a = y%a ∧ (x < y → E < x)

structure AxisLift (a E b d W U : ℕ) : Prop where
  quo : W/b ≤ U/d
  modQ : (W/b)%a = (U/d)%a
  hi : Growth a E (W%b) (U%d)
  lo : Growth a E (b-W%b) (d-U%d)

private theorem mark_growth {x y : ℕ} (f : ℕ → ℕ)
    (small : ∑ i ∈ range b, f i ≤ E) (h : Growth a E x y)
    (w : ℕ) (le : w+x ≤ b) :
    ∃ i : ℕ, x=y ∨ (w≤i ∧ i<w+x ∧ f i=0) := by
  by_cases e : x=y
  · exact ⟨0,Or.inl e⟩
  have big := h.2.2 (lt_of_le_of_ne h.1 e)
  have sub : axis w x ⊆ range b := fun i hi => mem_range.mpr ((axis_mem.mp hi).2.trans_le le)
  by_contra neg
  have nf (i) (hi : i∈axis w x) : 1≤f i := by
    by_contra hc
    exact neg ⟨i,Or.inr ⟨(axis_mem.mp hi).1,(axis_mem.mp hi).2,by omega⟩⟩
  have ie := ((sum_le_sum nf).trans (sum_le_sum_of_subset_of_nonneg sub
    (fun i _ _ => Nat.zero_le (f i)))).trans small
  simp only [sum_const,smul_eq_mul,mul_one,axis_card] at ie
  omega

theorem choose_weights (f : ℕ → ℕ) (small : ∑ i ∈ range b, f i ≤ E)
    (hr : r ≤ b) (ht : t ≤ d)
    (l : Growth a E r t) (m : Growth a E (b-r) (d-t)) :
    ∃ u : ℕ → ℕ, (∀ i<b, ∃ k : ℕ, u i = 1+a*k) ∧
        (∀ i<b, u i * f i = f i) ∧
        (∑ i ∈ range b, u i) = d ∧ (∑ i ∈ range r, u i) = t := by
  obtain ⟨i,hi⟩ := mark_growth f small l 0 (by omega)
  obtain ⟨j,hj⟩ := mark_growth f small m r (by omega)
  let x := t-r
  let y := d-t-(b-r)
  have dx : a ∣ x := (Nat.modEq_iff_dvd' l.1).mp l.2.1
  have dy : a ∣ y := (Nat.modEq_iff_dvd' m.1).mp m.2.1
  let u (z : ℕ) := 1+(if z=i then x else 0)+(if z=j then y else 0)
  have sums (L : ℕ) : ∑ z ∈ range L, u z =
      L+(if i<L then x else 0)+(if j<L then y else 0) := by
    simp only [u,sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_range,sum_ite_eq',mem_range]
  refine ⟨u,?_,?_,?_,?_⟩
  · intro z _
    have e : a ∣ ((if z=i then x else 0)+(if z=j then y else 0)) := by
      apply Nat.dvd_add
      · split
        · exact dx
        · exact dvd_zero _
      · split
        · exact dy
        · exact dvd_zero _
    obtain ⟨k,hk⟩ := e
    exact ⟨k,by dsimp only [u]; rw [add_assoc,hk]⟩
  · intro z _
    by_cases h : f z=0
    · simp [h]
    have a₁ : (if z=i then x else 0)=0 := by
      split
      · rename_i e
        subst z
        dsimp only [x]
        omega
      · rfl
    have a₂ : (if z=j then y else 0)=0 := by
      split
      · rename_i e
        subst z
        dsimp only [y]
        omega
      · rfl
    simp [u,a₁,a₂]
  · have lt0 := l.1
    have lt1 := m.1
    rw [sums]
    dsimp only [x,y]
    split_ifs <;> omega
  · have lt0 := l.1
    rw [sums]
    dsimp only [x,y]
    split_ifs <;> omega

#print axioms choose_weights
end PalletLoading.Grids
