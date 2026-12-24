import ProjectionBase
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Constructions

/-! One-point Euclidean extension by maximizing a variance on a simplex.
The points to interpolate may be indexed by an arbitrary type. -/

namespace CriticalFrames.Geometry.Extension
noncomputable section
open Finset
variable {m n : ℕ} {ι : Type*}

lemma dist_sq (x z : Vec m) : sq (x-z) = sq x + sq z - 2*ip x z := by
  rw [sq,sub_ip,ip_sub,ip_sub,ip_comm z x]
  unfold sq
  ring

def avg (S : Finset ι) (p : ι → ℝ) (x : ι → Vec m) :=
  ∑ i ∈ S, p i • x i

def weights (S : Finset ι) : Set (ι → ℝ) :=
  {p | ∀ i, p i ∈ Set.Icc (0:ℝ) 1} ∩ {p | ∑ i ∈ S, p i = 1}

lemma compact_weights (S : Finset ι) : IsCompact (weights S) := by
  apply IsCompact.inter_right
  · exact isCompact_pi_infinite (s:=fun _ : ι => Set.Icc (0:ℝ) 1) (fun _ => isCompact_Icc)
  · exact isClosed_eq (continuous_finset_sum S fun i _ => continuous_apply i) continuous_const

lemma average_pair (S : Finset ι) (p : ι → ℝ) (x : ι → Vec m) (i : ι) :
    ∑ j ∈ S, p j * ip (x i) (x j) = ip (x i) (avg S p x) := by
  simp only [avg, ip_sum, ip_smul]

lemma double_average (S : Finset ι) (p : ι → ℝ) (x : ι → Vec m) :
    ∑ i ∈ S, p i * ip (x i) (avg S p x) = sq (avg S p x) := by
  conv => rhs; rw [sq]; lhs; unfold avg
  rw [sum_ip]
  simp only [smul_ip]

def power (S : Finset ι) (b : ι → ℝ) (x : ι → Vec m) (a : ℝ) (p : ι → ℝ) :=
  (∑ i ∈ S, p i * b i) - a * sq (avg S p x)

lemma nonpos {S : Finset ι} {p : ι → ℝ} {x : ι → Vec m} {y : ι → Vec n} {a : ℝ}
    (hp : p ∈ weights S) (h : ∀ i j, a * sq (x i - x j) ≤ sq (y i - y j)) :
    power S (fun i => a * sq (x i) - sq (y i)) x a p ≤ 0 := by
  let b i := a * sq (x i) - sq (y i)
  let B := ∑ j ∈ S, p j * b j
  have hsum : (∑ i ∈ S, p i) = 1 := hp.2
  have bound (i : ι) :
      b i + B ≤ 2*(a * ip (x i) (avg S p x) - ip (y i) (avg S p y)) := by
    have z : ∑ j ∈ S, (p j * b i + p j * b j) ≤
        ∑ j ∈ S, 2*(a*(p j*ip (x i) (x j)) - p j*ip (y i) (y j)) := by
      apply sum_le_sum
      intro j _
      have t := h i j
      rw [dist_sq,dist_sq] at t
      have t' := mul_le_mul_of_nonneg_left t (hp.1 j).1
      unfold b
      linarith only [t']
    rw [sum_add_distrib,←sum_mul,hsum,one_mul,←mul_sum,sum_sub_distrib,
      ←mul_sum,average_pair,average_pair] at z
    exact z
  have main : ∑ i ∈ S, (p i*b i + p i*B) ≤
      ∑ i ∈ S, 2*(a*(p i*ip (x i) (avg S p x)) - p i*ip (y i) (avg S p y)) := by
    apply sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_left (bound i) (hp.1 i).1]
  rw [sum_add_distrib,←sum_mul,hsum,one_mul,←mul_sum,sum_sub_distrib,
    ←mul_sum,double_average,double_average] at main
  change B+B ≤ _ at main
  change B - a * sq (avg S p x) ≤ 0
  linarith only [main,sq_ge (avg S p y)]

lemma cont_sq {X : Type*} [TopologicalSpace X] (z : X → Vec m) (hz : Continuous z) :
    Continuous (fun u => sq (z u)) := by
  simp only [sq_sum]
  exact continuous_finset_sum univ (fun j _ => ((continuous_apply j).comp hz).pow 2)

lemma cont_power (S : Finset ι) (b : ι → ℝ) (x : ι → Vec m) (a : ℝ) :
    Continuous (power S b x a) := by
  unfold power
  apply Continuous.sub
  · exact continuous_finset_sum S (fun i _ => (continuous_apply i).mul continuous_const)
  · apply continuous_const.mul
    apply cont_sq
    apply continuous_pi
    intro j
    simp only [avg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact continuous_finset_sum S (fun i _ => (continuous_apply i).mul continuous_const)

lemma improve_weight {S : Finset ι} {p : ι → ℝ} {x : ι → Vec m} {a : ℝ}
    (hp : p ∈ weights S) (ha : 0 < a) (b : ι → ℝ) {i : ι} (hi : i ∈ S)
    (best : IsMaxOn (power S b x a) (weights S) p) :
    b i + a * sq (avg S p x) - 2*a*ip (x i) (avg S p x) ≤ power S b x a p := by
  classical
  by_contra! hn
  let z := avg S p x
  let f := power S b x a p
  let d := b i + a * sq z - 2*a*ip (x i) z - f
  have hd : 0 < d := sub_pos.mpr hn
  let cost := a * sq (x i-z)
  have hc : 0 ≤ cost := mul_nonneg ha.le (sq_ge _)
  let u := d/(d+cost)
  have hdc : 0 < d+cost := add_pos_of_pos_of_nonneg hd hc
  have hu : 0 < u := div_pos hd hdc
  have hv : u ≤ 1 := (div_le_one hdc).mpr (le_add_of_nonneg_right hc)
  have he : u*(d+cost)=d := div_mul_cancel₀ _ hdc.ne'
  let q (j : ι) := (1-u)*p j + if j=i then u else 0
  have hq : q ∈ weights S := by
    constructor
    · intro j
      have hj : 0 ≤ p j := (hp.1 j).1
      have hj' : p j ≤ 1 := (hp.1 j).2
      have h1 := mul_nonneg (sub_nonneg.mpr hv) hj
      have h2 := mul_le_mul_of_nonneg_left hj' (sub_nonneg.mpr hv)
      dsimp [q]
      split <;> constructor <;> linarith
    · change ∑ j ∈ S, q j = 1
      have hsum : ∑ j ∈ S, p j = 1 := hp.2
      simp only [q,sum_add_distrib,←mul_sum,hsum]
      simp [hi]
  have hz : avg S q x = (1-u) • z + u • x i := by
    unfold avg
    simp only [q,add_smul,mul_smul,ite_smul,zero_smul,sum_add_distrib,←smul_sum]
    simp [hi,z,avg]
  have hb : (∑ j ∈ S, q j*b j) = (1-u)*(∑ j ∈ S, p j*b j) + u*b i := by
    simp only [q,add_mul,ite_mul,zero_mul,mul_assoc,sum_add_distrib,←mul_sum]
    simp [hi]
  have hw : power S b x a q = f + u * (d-u*cost) := by
    change (∑ j ∈ S,q j*b j)-a*sq (avg S q x) = _
    rw [hb,hz]
    unfold d cost f power
    change _ = _ - a*sq z + u*(b i + a*sq z - 2*a*ip (x i) z -
      (_ - a * sq z) - u*(a*sq (x i-z)))
    rw [dist_sq]
    simp only [sq,ip_add,add_ip,ip_smul,smul_ip,ip_comm z (x i)]
    ring
  have hw' : d-u*cost = u*d := by linarith only [he]
  have hbad : f < power S b x a q := by
    rw [hw,hw']
    exact lt_add_of_pos_right _ (mul_pos hu (mul_pos hu hd))
  exact (not_lt.mpr (best hq)) hbad

lemma finite_point {x : ι → Vec m} {y : ι → Vec n} {a : ℝ}
    (ha : 0 < a) (h : ∀ i j, a * sq (x i - x j) ≤ sq (y i - y j))
    (S : Finset ι) (hS : S.Nonempty) :
    ∃ z : Vec m, ∀ i ∈ S, a * sq (x i-z) ≤ sq (y i) := by
  classical
  obtain ⟨j,hj⟩ := hS
  have ne : (weights S).Nonempty := by
    refine ⟨fun i => if i=j then 1 else 0, ?_, ?_⟩
    · intro i
      by_cases h : i = j <;> simp [h]
    · change (∑ i ∈ S, if i=j then (1:ℝ) else 0) = 1
      simp [hj]
  let b i := a * sq (x i) - sq (y i)
  obtain ⟨p,hp,best⟩ := (compact_weights S).exists_isMaxOn ne (cont_power S b x a).continuousOn
  refine ⟨avg S p x,?_⟩
  intro i hi
  have hb := (improve_weight hp ha b hi best).trans (nonpos hp h)
  rw [dist_sq]
  unfold b at hb
  linarith only [hb]

/-- One point of a Euclidean extension, translated so the new data are zero. -/
theorem one_point {x : ι → Vec m} {y : ι → Vec n} {a : ℝ}
    (ha : 0 < a) (h : ∀ i j, a * sq (x i - x j) ≤ sq (y i - y j)) :
    ∃ z : Vec m, ∀ i, a * sq (x i-z) ≤ sq (y i) := by
  classical
  by_cases hi : Nonempty ι
  · obtain ⟨j⟩ := hi
    let r := Real.sqrt (sq (y j)/a)
    let box := {z : Vec m | ∀ k, z k ∈ Set.Icc (x j k-r) (x j k+r)}
    have hb : IsCompact box := isCompact_pi_infinite
      (s := fun k => Set.Icc (x j k-r) (x j k+r)) (fun _ => isCompact_Icc)
    let sets (i : ι) := {z : Vec m | a*sq (x i-z) ≤ sq (y i)}
    have closed : ∀ i, IsClosed (sets i) := by
      intro i
      apply isClosed_le _ continuous_const
      exact continuous_const.mul (cont_sq _ (continuous_const.sub continuous_id))
    have hit (u : Finset ι) : (box ∩ ⋂ i ∈ u, sets i).Nonempty := by
      obtain ⟨z,hz⟩ := finite_point ha h (insert j u) ⟨j,mem_insert_self _ _⟩
      refine ⟨z,?_,Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi =>
        hz i (mem_insert_of_mem hi)⟩
      intro k
      have ht : sq (x j-z) ≤ sq (y j)/a := (le_div_iff₀' ha).mpr (hz j (mem_insert_self _ _))
      rw [sq_sum] at ht
      have hd : (x j k-z k)^2 ≤ sq (y j)/a :=
        le_trans (single_le_sum (f:=fun i => ((x j-z) i)^2)
          (fun _ _ => sq_nonneg _) (mem_univ k)) ht
      have h1 : x j k-z k ≤ r := Real.le_sqrt_of_sq_le hd
      have h2 : -(x j k-z k) ≤ r := Real.le_sqrt_of_sq_le (by rw [neg_sq]; exact hd)
      exact ⟨by linarith,by linarith⟩
    obtain ⟨z,_,hz⟩ := hb.inter_iInter_nonempty sets closed hit
    exact ⟨z,Set.mem_iInter.mp hz⟩
  · exact ⟨0,fun i => (hi ⟨i⟩).elim⟩

end
end CriticalFrames.Geometry.Extension
#print axioms CriticalFrames.Geometry.Extension.one_point
