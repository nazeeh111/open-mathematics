import SampleTable
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi

/-!
An integer Helly argument for sampled-scale rejection certificates.

Take a minimal family of rows whose positive regions cover the domain.
Raise the integer thresholds jointly as far as possible. Each row then
has a witness only one unit over its threshold. Two such witnesses
with identical coordinate parities would have a feasible midpoint.
-/

namespace PalletLoading.Support.Sampling.Helly
open Finset

variable {α β ι : Type} [Fintype β]

/-- The abstract argument uses only the number of colors and an exact
midpoint for any two points of the same color. The domain may be infinite. -/
theorem small_cover (S : Finset ι) (D : α → Prop) (cost : ι → α → ℤ)
    (color : α → β)
    (mid : ∀ x y, D x → D y → color x=color y →
      ∃ z, D z ∧ ∀ i ∈ S, 2*cost i z=cost i x+cost i y)
    (reject : ∀ x, D x → ∃ i ∈ S, 0<cost i x) :
    ∃ T ⊆ S, T.card≤Fintype.card β ∧ ∀ x, D x → ∃ i ∈ T, 0<cost i x := by
  classical
  let covers (T : Finset ι) := ∀ x, D x → ∃ i ∈ T, 0<cost i x
  let candidates := S.powerset.filter covers
  have non : candidates.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (fun _ h => h),reject⟩⟩
  obtain ⟨T,h,minimal⟩ := exists_min_image candidates Finset.card non
  obtain ⟨mem,works⟩ := mem_filter.mp h
  have sub := mem_powerset.mp mem
  let f (i : T) (x : α) := cost i.val x
  have exclusive (i : T) : ∃ x, D x ∧ ∀ j : T, j≠i → f j x≤0 := by
    have missing : ¬covers (T.erase i.val) := by
      intro u
      have g := minimal _ (mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),u⟩)
      exact (not_le.mpr (card_erase_lt_of_mem i.property)) g
    unfold covers at missing
    push_neg at missing
    obtain ⟨x,dx,hx⟩ := missing
    exact ⟨x,dx,fun j ne => hx _ (mem_erase.mpr
      ⟨fun e => ne (Subtype.ext e),j.property⟩)⟩
  choose point inside alone using exclusive
  let valid (t : T → ℕ) := ∀ x, D x → ∃ i : T, (t i:ℤ)<f i x
  let mass (t : T → ℕ) := ∑ i : T, t i
  let cap := ∑ i : T, (f i (point i)).toNat
  have bound (t) (v : valid t) : mass t≤cap := by
    refine sum_le_sum fun i _ => ?_
    obtain ⟨j,g⟩ := v _ (inside i)
    by_cases eq : j=i
    · subst j
      omega
    · have bad := alone i j eq
      omega
  let possible (s : ℕ) := ∃ t, valid t ∧ mass t=s
  have zero : possible 0 := by
    refine ⟨fun _ => 0,?_,by simp [mass]⟩
    intro x dx
    obtain ⟨i,hi,g⟩ := works x dx
    exact ⟨⟨i,hi⟩,by simpa [f] using g⟩
  let best := Nat.findGreatest possible cap
  have attained : possible best := Nat.findGreatest_spec (Nat.zero_le cap) zero
  obtain ⟨t,vt,total⟩ := attained
  have witness (i : T) : ∃ x, D x ∧
      ∀ j : T, f j x ≤ (t j:ℤ)+(if j=i then 1 else 0) := by
    let inc (j : T) := t j + if j=i then 1 else 0
    have step : mass inc=mass t+1 := by simp [mass,inc,sum_add_distrib]
    have fail : ¬valid inc := by
      intro ok
      have b : mass inc≤best :=
        Nat.le_findGreatest (bound _ ok) (show possible (mass inc) from ⟨inc,ok,rfl⟩)
      omega
    unfold valid at fail
    push_neg at fail
    obtain ⟨x,dx,hx⟩ := fail
    exact ⟨x,dx,fun j => by simpa [inc] using hx j⟩
  choose v dv near using witness
  have inj : Function.Injective (fun i => color (v i)) := by
    intro i j eq
    by_contra distinct
    obtain ⟨z,dz,half⟩ := mid _ _ (dv i) (dv j) eq
    obtain ⟨k,g⟩ := vt z dz
    have e : 2*f k z=f k (v i)+f k (v j) := half k.val (sub k.property)
    have a := near i k
    have b := near j k
    by_cases h : k=i
    · subst k
      rw [if_pos rfl] at a
      rw [if_neg distinct] at b
      omega
    · rw [if_neg h] at a
      split_ifs at b <;> omega
  refine ⟨T,sub,?_,works⟩
  simpa using Fintype.card_le_of_injective _ inj

abbrev Point := Fin 5 → ℕ
def Midpoint (x y z : Point) := ∀ i, z i+z i=x i+y i

/-- Each point has one of 32 possible parity vectors. Fixed domain
conditions are retained when choosing the smaller family of rows. -/
theorem five (S : Finset ι) (D : Point → Prop) (cost : ι → Point → ℤ)
    (closed : ∀ x y z, D x → D y → Midpoint x y z → D z)
    (linear : ∀ x y z, D x → D y → Midpoint x y z →
      ∀ i ∈ S, 2*cost i z=cost i x+cost i y)
    (reject : ∀ x, D x → ∃ i ∈ S, 0<cost i x) :
    ∃ T ⊆ S, T.card≤32 ∧ ∀ x, D x → ∃ i ∈ T, 0<cost i x := by
  let parity (x : Point) (i : Fin 5) : Fin 2 := ⟨x i%2,Nat.mod_lt _ (by decide)⟩
  have card : Fintype.card (Fin 5 → Fin 2)=32 := by simp
  rw [← card]
  apply small_cover S D cost parity _ reject
  intro x y dx dy same
  let z (i : Fin 5) := (x i+y i)/2
  have h : Midpoint x y z := by
    intro i
    have e : x i%2=y i%2 := congrArg Fin.val (congrFun same i)
    unfold z
    omega
  exact ⟨z,closed x y z dx dy h,linear x y z dx dy h⟩

#print axioms small_cover
#print axioms five
end PalletLoading.Support.Sampling.Helly
