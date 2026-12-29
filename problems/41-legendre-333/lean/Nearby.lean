import Distance

/-!
A near alignment in a Legendre pair controls an entire family of words.
At each site choose either of the two signs. The choices need not be
the same at different sites or for the two comparison words. The finite
length-37 exclusions are not assumptions of this estimate.
-/
namespace Legendre.Nearby

open Distance Finset
set_option maxHeartbeats 1500000

def chooseFrom (a b c : I → ℤ) : Prop := ∀ i, c i = a i ∨ c i = b i

def mism (x y : ℤ) : ℤ := if x = y then 0 else 1

theorem sign {a b c : I → ℤ} (H : IsPair a b) (hc : chooseFrom a b c) (i : I) :
    c i = 1 ∨ c i = -1 := by
  rcases hc i with ha | hb
  · exact ha.symm ▸ (H.1 i).1
  · exact hb.symm ▸ (H.1 i).2

theorem local_bound (a b c x y z : ℤ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (hc : c = a ∨ c = b) (hz : z = x ∨ z = y) :
    |2*c*z - (a*x+b*y)| ≤ 2*mism a b + 2*mism x y := by
  rcases hc with rfl | rfl <;> rcases hz with rfl | rfl <;>
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    norm_num [mism,ha,hb,hx,hy]

theorem estimate {a b c d : I → ℤ} (H : IsPair a b) (hc : chooseFrom a b c)
    (hd : chooseFrom a b d) (s : I) (hs : s ≠ 0) :
    |(∑ i, c i * d (i+s)) + 1| ≤ 2 * dist a b := by
  have tr := Equiv.sum_comp (Equiv.addRight s) (fun i => 2*mism (a i) (b i))
  have same : (∑ i, 2*mism (a (i+s)) (b (i+s))) =
      ∑ i, 2*mism (a i) (b i) := tr
  have r : |∑ i, (2*c i*d (i+s) - (a i*a (i+s) + b i*b (i+s)))| ≤
      ∑ i, (2*mism (a i) (b i) + 2*mism (a (i+s)) (b (i+s))) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    exact local_bound _ _ _ _ _ _ (H.1 i).1 (H.1 i).2 (H.1 (i+s)).1
      (H.1 (i+s)).2 (hc i) (hd (i+s))
  have h := H.2.2.2 s hs
  unfold corr at h
  simp only [sum_sub_distrib, sum_add_distrib, same, mul_assoc,
    ← mul_sum, h] at r
  unfold dist
  unfold mism at r
  rw [abs_le] at r ⊢
  omega

theorem discrete {c d : I → ℤ} (hc : ∀ i, c i = 1 ∨ c i = -1)
    (hd : ∀ i, d i = 1 ∨ d i = -1) :
    (∑ i, c i * d i) + 2 * dist c d = 333 := by
  calc
    _ = ∑ _ : I, (1:ℤ) := by
      unfold dist
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rcases hc i with p | p <;> rcases hd i with q | q <;> norm_num [p,q]
    _ = 333 := by simp [I,ZMod.card]

theorem parity {c d : I → ℤ} (hc : ∀ i, c i = 1 ∨ c i = -1)
    (hd : ∀ i, d i = 1 ∨ d i = -1) (h : ∑ i, c i = ∑ i, d i) :
    2 ∣ dist c d := by
  let z := fun i => if c i = 1 ∧ d i = -1 then (1:ℤ) else 0
  have eq : 2*dist c d + (∑ i, c i) - (∑ i, d i) = 4*∑ i, z i := by
    unfold dist
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    rcases hc i with p | p <;> rcases hd i with q | q <;> norm_num [z,p,q]
  exact ⟨∑ i, z i, by omega⟩

theorem band {a b c d : I → ℤ} (H : IsPair a b) (hc : chooseFrom a b c)
    (hd : chooseFrom a b d) (m : dist a b = 8) (s : I) (hs : s ≠ 0) :
    159 ≤ dist c (fun i => d (i+s)) ∧ dist c (fun i => d (i+s)) ≤ 175 := by
  have e := estimate H hc hd s hs
  rw [abs_le] at e
  have u := discrete (sign H hc) (d:=fun i => d (i+s)) (fun i => sign H hd (i+s))
  change (∑ i, c i * d (i+s)) + 2 * dist c (fun i => d (i+s)) = 333 at u
  rw [m] at e
  constructor <;> linarith [e.1,e.2,u]

theorem balanced {a b c d : I → ℤ} (H : IsPair a b) (hc : chooseFrom a b c)
    (hd : chooseFrom a b d) (m : dist a b = 8) (s : I) (hs : s ≠ 0)
    (eq : ∑ i, c i = ∑ i, d i) :
    160 ≤ dist c (fun i => d (i+s)) ∧ dist c (fun i => d (i+s)) ≤ 174 := by
  have u := band H hc hd m s hs
  have e := parity (sign H hc) (d:=fun i => d (i+s)) (fun i => sign H hd (i+s))
    (eq.trans (Equiv.sum_comp (Equiv.addRight s) d).symm)
  omega

theorem other_shifts {a b : I → ℤ} (H : IsPair a b)
    (m : dist a b = 8) (s : I) (hs : s ≠ 0) :
    160 ≤ dist a (fun i => b (i+s)) ∧ dist a (fun i => b (i+s)) ≤ 174 :=
  balanced H (fun _ => Or.inl rfl) (fun _ => Or.inr rfl) m s hs
    (H.2.1.trans H.2.2.1.symm)

end Legendre.Nearby
