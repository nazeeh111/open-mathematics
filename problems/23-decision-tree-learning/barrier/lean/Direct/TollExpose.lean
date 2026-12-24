import Direct.TollMerge

/-! Every negative term of the logical gate exposes the corresponding disjunction. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {S : J → Finset I} {g : J → Fb I} {A : Finset J} {i : J}
    {q : Fb J} {f : Fb I}

def bans (A : Finset J) : Input J := fun i => decide (i ∉ A)
def negative (q : Fb J) (A : Finset J) : Prop :=
  q (bans A) = false ∧ ∀ i ∈ A, q (Crown.pin (bans A) i true) = true

omit [DecidableEq I] [Fintype I] [Fintype J] in
theorem decisive (up : increasing q) (p : negative q A) (x : Input J)
    (out : ∀ j ∉ A, x j = true) : q x = true ↔ ∃ j ∈ A, x j = true := by
  constructor
  · intro hit
    by_contra bad
    have eq : x = bans A := by
      funext j
      by_cases h : j ∈ A
      · have v : x j = false :=
          Bool.eq_false_iff.mpr (fun e => bad ⟨j,h,e⟩)
        simp [bans,h,v]
      simp [bans,h,out j h]
    rw [eq,p.1] at hit
    contradiction
  rintro ⟨j,hj,e⟩
  apply up _ _ _ (p.2 _ hj)
  intro i hi
  by_cases h : i = j
  · exact h.symm ▸ e
  exact out i (by simpa [Crown.pin,h,bans] using hi)

omit [Fintype I] [Fintype J] in
theorem Independent.complete (d : Independent S g) (a : ∀ i, live (g i)) (B : Finset J) :
    ∃ x : Input I, ∀ i ∈ B, g i x = true := by
  induction B using Finset.induction_on with
  | empty => exact ⟨fun _ => false, by simp⟩
  | @insert i B h ih =>
    obtain ⟨x,v⟩ := ih
    obtain ⟨y,p⟩ := live_values (a i) true
    refine ⟨splice (S i) y x,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|e
    · exact (d.localize j _ y (by intro t u; simp [splice,u])).trans p
    exact (d.localize j _ x (by
      intro t u
      simp [splice,d.outside h e u])).trans (v _ e)

omit [Fintype I] in
theorem Independent.restrict_or (d : Independent S g) (a : ∀ i, live (g i))
    (up : increasing q) (p : negative q A) (law : ∀ x, f x = q (fun i => g i x)) :
    ∃ y, slice f (A.biUnion S) y = unionBit g A := by
  obtain ⟨y,all⟩ := d.complete a univ
  refine ⟨y,?_⟩
  funext x
  let z := splice (A.biUnion S) x y
  have out : ∀ i ∉ A, g i z = true := by
    intro i off
    apply Eq.trans _ (all i (mem_univ _))
    apply d.localize i
    intro k hk
    have nh : k ∉ A.biUnion S := by
      intro hm
      obtain ⟨j,hj,t⟩ := mem_biUnion.mp hm
      exact d.outside off hj t hk
    simp [z,splice,nh]
  have inside : ∀ i ∈ A, g i z = g i x := by
    intro i hi
    apply d.localize i
    intro k hk
    have hy : k ∈ A.biUnion S := mem_biUnion.mpr ⟨i,hi,hk⟩
    simp [z,splice,hy]
  change f z = _
  rw [law]
  apply Bool.eq_iff_iff.mpr
  rw [decisive up p _ out,union_true]
  exact ⟨fun ⟨j,hj,e⟩ => ⟨j,hj,(inside _ hj).symm.trans e⟩,
    fun ⟨j,hj,e⟩ => ⟨j,hj,(inside _ hj).trans e⟩⟩

theorem Independent.charge (d : Independent S g) (a : ∀ i, live (g i))
    (up : increasing q) (p : negative q A) (law : ∀ x, f x = q (fun i => g i x)) :
    (∏ i ∈ A, U false (g i)) ≤ U false f := by
  obtain ⟨y,e⟩ := d.restrict_or a up p law
  have h := U_slice false (A.biUnion S) y f
  rw [e] at h
  exact (d.product A).trans h

end Direct.Toll
