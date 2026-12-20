import QuquartTree
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
Absorb common output unitaries into the receiver's first Kraus operators.
State phases and party transposition preserve the physical coordinates.
-/

namespace LOCC.QuquartTree
open Matrix
noncomputable section

def Special (U : Gate) : Prop := Uᴴ * U = 1 ∧ det U = 1

def normalized (U : Input) : Prop :=
  orthogonalUnitaries U ∧ U 0 = 1 ∧ ∀ i, det (U i) = 1

theorem Special.one : Special 1 := by simp [Special]

theorem Special.adjoint {U : Gate} (h : Special U) : Special Uᴴ := by
  unfold Special
  rw [conjTranspose_conjTranspose,det_conjTranspose,h.2,star_one]
  exact ⟨Matrix.mul_eq_one_comm.mp h.1,rfl⟩

theorem Special.mul {U V : Gate} (hu : Special U) (hv : Special V) :
    Special (U * V) := by
  refine ⟨?_,by rw [det_mul,hu.2,hv.2,one_mul]⟩
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Vᴴ Uᴴ U,
    hu.1,Matrix.mul_one,hv.1]

theorem unitary_det {U : Gate} (h : Uᴴ * U = 1) : star (det U) * det U = 1 := by
  rw [← det_conjTranspose,← det_mul,h,det_one]

theorem unit_power_root (a : ℂ) (h : star a * a = 1) {n : ℕ} (hn : n ≠ 0) :
    ∃ b : ℂ, b^n = a ∧ star b * b = 1 := by
  let b := a ^ ((n:ℂ)⁻¹)
  have root : b^n = a := Complex.cpow_nat_inv_pow a hn
  refine ⟨b,root,?_⟩
  have one : (Complex.normSq b)^n = 1 := by
    rw [← map_pow,root]
    apply Complex.ofReal_injective
    rw [Complex.normSq_eq_conj_mul_self,← Complex.star_def,h,Complex.ofReal_one]
  have norm : Complex.normSq b = 1 :=
    (pow_left_inj₀ (Complex.normSq_nonneg b) zero_le_one hn).mp (by rwa [one_pow])
  rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,norm,Complex.ofReal_one]

theorem special_phase {U : Gate} (h : Uᴴ * U = 1) :
    ∃ c : ℂ, star c * c = 1 ∧ Special (c • U) := by
  have hdet : star (star (det U)) * star (det U) = 1 := by
    rw [star_star,mul_comm,unitary_det h]
  obtain ⟨c,hc,cunit⟩ := unit_power_root _ hdet (show (4:ℕ) ≠ 0 by decide)
  refine ⟨c,cunit,?_,?_⟩
  · rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,cunit,
      one_smul,h]
  · rw [det_smul,Fintype.card_fin,hc,unitary_det h]

theorem trace_orthogonal {U : Input} (h : orthogonalUnitaries U)
    {i j : Label} (ne : i ≠ j) : trace ((U i)ᴴ * U j) = 0 := h.2 i j ne

theorem normalized_relative {U : Input} (h : normalized U) (i j : Label) :
    Special (U j * (U i)ᴴ) :=
  Special.mul ⟨h.1.1 j,h.2.2 j⟩ (Special.adjoint ⟨h.1.1 i,h.2.2 i⟩)

theorem normalized_relative_trace {U : Input} (h : normalized U) {i j : Label}
    (ne : i ≠ j) : trace (U j * (U i)ᴴ) = 0 := by
  rw [trace_mul_comm,trace_orthogonal h.1 ne]

theorem normalize_input {U : Input} (h : orthogonalUnitaries U) :
    ∃ L : Gate, ∃ c : Label → ℂ, Lᴴ * L = 1 ∧ (∀ i, star (c i) * c i = 1) ∧
      normalized (fun i => c i • (L * U i)) := by
  let L := (U 0)ᴴ
  have hL : Lᴴ * L = 1 := by
    rw [show L = (U 0)ᴴ from rfl,conjTranspose_conjTranspose,Matrix.mul_eq_one_comm,h.1 0]
  have prod (i j : Label) : (L * U i)ᴴ * (L * U j) = (U i)ᴴ * U j := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Lᴴ L,hL,Matrix.mul_one]
  have ph (i : Label) : ∃ c : ℂ, star c * c = 1 ∧ Special (c • (L * U i)) ∧
      (i = 0 → c = 1) := by
    by_cases z : i = 0
    · subst i
      exact ⟨1,by simp,by rw [one_smul,show L * U 0 = 1 from h.1 0]; exact Special.one,
        fun _ => rfl⟩
    · obtain ⟨a,ha,hs⟩ := special_phase (show (L * U i)ᴴ * (L * U i) = 1 by
        rw [prod,h.1 i])
      exact ⟨a,ha,hs,fun hz => (z hz).elim⟩
  let c := fun i => Classical.choose (ph i)
  have data (i : Label) : star (c i) * c i = 1 ∧ Special (c i • (L * U i)) ∧
      (i = 0 → c i = 1) := Classical.choose_spec (ph i)
  refine ⟨L,c,hL,fun i => (data i).1,⟨fun i => (data i).2.1.1,?_⟩,?_,
    fun i => (data i).2.1.2⟩
  · intro i j ne
    change trace ((c i • (L * U i))ᴴ * (c j • (L * U j))) = 0
    rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,prod,trace_smul,trace_smul,
      trace_orthogonal h ne,smul_zero,smul_zero]
  · change c 0 • (L * U 0) = 1
    rw [(data 0).2.2 rfl,one_smul]
    exact h.1 0

def absorb (K : Protocol) (L : Gate) (s : Slot) : Gate :=
  match s with
  | .b₁ a b => K (.b₁ a b) * L
  | _ => K s

theorem absorb_complete {K : Protocol} (h : complete K) {L : Gate} (unit : Lᴴ * L = 1) :
    complete (absorb K L) := by
  refine ⟨h.1,?_,h.2.2.1,h.2.2.2⟩
  intro a
  unfold instrument
  calc
    _ = Lᴴ * (∑ b, (K (.b₁ a b))ᴴ * K (.b₁ a b)) * L := by
      simp only [absorb,conjTranspose_mul, Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
    _ = 1 := by rw [h.2.1 a,Matrix.mul_one,unit]

theorem exactTree_absorb {U : Input} {L : Gate} {c : Label → ℂ}
    (unit : Lᴴ * L = 1) (phases : ∀ i, star (c i) * c i = 1)
    (success : exactTree (fun i => c i • (L * U i))) : exactTree U := by
  obtain ⟨K,hK,win⟩ := success
  refine ⟨absorb K L,absorb_complete hK unit,?_⟩
  intro i a b d j wrong
  have nz : c i ≠ 0 := by
    intro z
    have eq := phases i
    rw [z,mul_zero] at eq
    exact zero_ne_one eq
  have eq : c i • branch U (absorb K L) i a b d j =
      branch (fun l => c l • (L * U l)) K i a b d j := by
    simp only [branch,absorb,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
    rw [smul_comm]
  exact (smul_eq_zero.mp (eq.trans (win i a b d j wrong))).resolve_left nz

theorem swap_orthogonal {U : Input} (h : orthogonalUnitaries U) :
    orthogonalUnitaries (swapInput U) := by
  have swap (i j : Label) : (swapInput U i)ᴴ * swapInput U j = (U j * (U i)ᴴ)ᵀ := by
    rw [transpose_mul]
    rfl
  constructor
  · intro i
    rw [swap,Matrix.mul_eq_one_comm.mp (h.1 i),transpose_one]
  · intro i j ne
    change trace ((swapInput U i)ᴴ * swapInput U j) = 0
    rw [swap,trace_transpose,trace_mul_comm,trace_orthogonal h ne]

theorem both_of_normalized (h : ∀ U, normalized U → exactTree U) :
    ∀ U, orthogonalUnitaries U → exactTree U ∧ exactTree (swapInput U) := by
  have direct (U : Input) (hu : orthogonalUnitaries U) : exactTree U := by
    obtain ⟨L,c,hL,hc,n⟩ := normalize_input hu
    exact exactTree_absorb hL hc (h _ n)
  exact fun U hu => ⟨direct U hu,direct _ (swap_orthogonal hu)⟩

end

#print axioms normalize_input
#print axioms exactTree_absorb
#print axioms both_of_normalized

end LOCC.QuquartTree
