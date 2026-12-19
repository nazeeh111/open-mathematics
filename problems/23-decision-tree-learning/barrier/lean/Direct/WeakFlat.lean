import Direct.WeakJoint

/-! All unmarked blocks obey the required correlation bound at once. -/

open Finset Direct.Coding
open scoped Classical
noncomputable section
namespace Direct.Weak
set_option maxHeartbeats 1900000

open Module Direct.Parity
variable {V B U : Type} [AddCommGroup V] [Module Bit V] [Fintype V]
  [Fintype B] [Fintype U] {s : ℕ}

def packer (t : ℕ) (e : Fin (t*Fintype.card U) ≃ U × Fin t) :
    (U → Block t) ≃ₗ[Bit] Block (t*Fintype.card U) where
  toFun x i := x (e i).1 (e i).2
  invFun x k j := x (e.symm (k,j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by funext k j; simp
  right_inv x := by funext i; simp

theorem pack_ip (t : ℕ) (e : Fin (t*Fintype.card U) ≃ U × Fin t) (x : U → Block t) :
    ip (packer t e x) = ∑ i, ip (x i) := by
  have q := Equiv.sum_comp e (fun z => quad (x z.1 z.2))
  rw [Fintype.sum_prod_type] at q
  exact q

theorem block_rank (t : ℕ) : finrank Bit (Block t) = 2*t := by
  unfold Block
  rw [finrank_pi_fintype]
  simp [Pair,finrank_prod,mul_comm]

theorem many_pairs (f : V →ₗ[Bit] (U → Block (2*s))) (a : V →ₗ[Bit] Bit)
    (b : U → Block (2*s)) (d : Bit)
    (hr : 3*s*Fintype.card U ≤ finrank Bit (LinearMap.range f)) :
    |∑ x, sign ((∑ i, ip (b i + (f x) i)) + (d + a x))| * (2:ℤ)^(s*Fintype.card U)
      ≤ Fintype.card V := by
  let e := Fintype.equivOfCardEq (α := Fin (2*s*Fintype.card U)) (β := U × Fin (2*s))
    (by simp [mul_comm])
  let p := packer (2*s) e
  let g := p.toLinearMap.comp f
  have ker : LinearMap.ker g = LinearMap.ker f := by
    ext x
    change p (f x) = 0 ↔ f x = 0
    rw [← map_zero p, p.injective.eq_iff]
  have hf := f.finrank_range_add_finrank_ker
  have hg := g.finrank_range_add_finrank_ker
  rw [ker] at hg
  have r : 2*s*Fintype.card U + s*Fintype.card U ≤ finrank Bit (LinearMap.range g) := by
    simp only [mul_assoc] at hr ⊢
    omega
  have h := phase_bound g a (p b) d (s*Fintype.card U) r
  have h' (x : V) : ip (p b + g x) = ∑ i, ip (b i + (f x) i) := by
    change ip (p b + p (f x)) = _
    rw [← map_add,pack_ip]
    rfl
  simp only [value,h'] at h
  exact h

/-- There is a single affordable marking for all remaining subsets,
all translates and all affine labels, including labels on the kernel. -/
theorem simultaneous (f : B → V →ₗ[Bit] Block (2*s)) :
    ∃ M : Finset B, s*M.card ≤ loss f univ ∧
      ∀ S : Finset B, Disjoint M S → S.Nonempty →
      ∀ (a : fixed f M →ₗ[Bit] Bit) (b : S → Block (2*s)) (d : Bit),
        |∑ x : fixed f M, sign ((∑ i, ip (b i + (joint f M S x) i)) + (d + a x))| *
          (2:ℤ)^(s*S.card) ≤ Fintype.card (fixed f M) := by
  obtain ⟨M,hc,h⟩ := flat_projection f s
  refine ⟨M,hc,?_⟩
  intro S hd hs a b d
  have q := h S hd hs
  rw [block_rank] at q
  have e : 3*s*Fintype.card S ≤ finrank Bit (LinearMap.range (joint f M S)) := by
    change 3*s*Fintype.card S ≤ leftDim f M S
    rw [Fintype.card_coe]
    simp only [mul_assoc] at q ⊢
    omega
  have c := many_pairs (joint f M S) a b d e
  rw [Fintype.card_coe] at c
  exact c

end Direct.Weak
