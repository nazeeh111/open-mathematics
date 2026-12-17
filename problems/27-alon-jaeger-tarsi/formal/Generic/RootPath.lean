import Generic.Boxes
/-! # Extracting the real character from a finite table of trace bounds -/
namespace AJT.Weights.Path

theorem from_table {q a : ℤ} {h : ℕ} (hq : 0 < q) (ha : 0 ≤ a) (au : a+1 < 2*q)
    (sa : q*num a q h < num a q (h+1))
    (sb : num (a+1) q (h+1) < q*num (a+1) q h)
    {c e : ℕ → ℤ} (c0 : c 0 = 2*q) (c1 : c 1 = a)
    (e0 : e 0 = 0) (e1 : e 1 = 1)
    (steps : (allF fun k : Fin (h-1) => decide (stepBound a q c e k.val)) = true) :
    ∃ z : ℝ, z ≠ 2 ∧ C z (h+1) = C z h ∧
      ∀ i, i ≤ h → |(q : ℝ)*C z i - c i| ≤ e i := by
  obtain ⟨z,lo,hi,r0⟩ := root_of_integer_signs a q h hq sa sb
  have ne : z ≠ 2 := by
    have h1 : (a : ℝ)+1 < 2*q := by exact_mod_cast au
    intro he
    rw [he,mul_comm] at hi
    exact (not_le_of_gt h1) hi
  have stepCheck (i : ℕ) (hi : i+2 ≤ h) : stepBound a q c e i :=
    of_decide_eq_true (allF_iff.mp steps ⟨i,by omega⟩)
  exact ⟨z,ne,r0,trace_enclosure a q h hq ha au z lo hi c e c0 c1 e0 e1 stepCheck⟩

#print axioms from_table
end AJT.Weights.Path
