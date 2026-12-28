import Direct.PairEnd
import Direct.ProbeTransfer

/-! Specialize the finite predicate construction to Grid Clique.
The choice of parameters, the decoder and an exceptional set
of random draws are all fixed before any graph is supplied. -/

open Finset Direct.Coding Direct.Parity Direct.Numeric Direct.Constraints UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Probe.Grid

set_option synthInstance.maxSize 7000
set_option maxHeartbeats 1800000

theorem assembled (r : ℕ) :
    ∃ h₀ : ℕ, ∀ h ≥ h₀, ∃ (s : Plan) (v b : ℕ) (E : Hom (h*Block.width h) s.N),
      Calibrated (h*Block.width h) r s v b ∧ Shape E s.l ∧
      0 < s.n ∧ Nat.log 2 s.n ≤ 4*timeFactor*h ∧ Nonempty (Plan.Decoder (s := s) E) ∧
      ∃ bad : Finset s.Sample, 8*bad.card ≤ Fintype.card s.Sample ∧
      ∀ (π : Plan.Decoder (s := s) E) (out : Column h (Block.width h)),
        Function.Surjective out → ∀ G : Graph h,
          Nonempty (Plan.Layouts (s := s) E (Block.edgeTest G out)) ∧
          ∀ f : Plan.Layouts (s := s) E (Block.edgeTest G out),
            Guarantee G out s.n r (s.coins b v 0) bad (Plan.oracle f) (Plan.trials π f) := by
  obtain ⟨m₀,every⟩ := Direct.Constraints.finite r
  refine ⟨max (2^16) m₀,?_⟩
  intro h big
  have large := (le_max_left _ _).trans big
  have hm : h ≤ h*Block.width h := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  obtain ⟨s,v,b,E,cal,code,prepared,all⟩ := every _ (((le_max_right _ _).trans big).trans hm)
  have pos : 0 < s.n := (Nat.zero_le _).trans_lt (cal.all 0 (Nat.zero_le _)).precision
  have size : h*h ≤ s.H^128 := by
    have hp : 0 < s.H := by rw [cal.field]; positivity
    have hi := Nat.pow_le_pow_left (hm.trans cal.lo) 2
    rw [← pow_mul,pow_two h] at hi
    exact hi.trans (Nat.pow_le_pow_right hp (by decide))
  have bounds := cal.all _ size
  have log := Block.scale (h := h) (by omega) cal.logs
  let bad := univ.filter fun d : s.Sample => ¬Plan.valid (s := s) E d
  refine ⟨s,v,b,E,cal,code,pos,log,prepared,bad,Plan.bad E bounds code,?_⟩
  intro π out surj G
  have ha : h*Block.width h ≤ s.a^3 := by
    rw [cal.arity,← pow_mul]
    exact cal.lo
  have cap := Block.input_bound (h := h) (Block.room large ha)
  have use := Block.uses G out
  obtain ⟨existsLayout,ok⟩ := all π _ size (Block.edgeTest G out) (Block.inputs _) ⟨cap,use⟩
  refine ⟨existsLayout,?_⟩
  intro f
  obtain ⟨bal,small,limit,searchOK⟩ := ok f
  have sat := (Block.sat G out surj).mpr
  refine ⟨bal,fun yes => small (sat yes),?_,?_,?_⟩
  ·
    intro d t
    rw [limit]
    exact Nat.mul_le_mul_left _ cal.more
  ·
    intro yes d hd t bound acc
    have good : Plan.valid (s := s) E d := by
      by_contra no
      exact hd (mem_filter.mpr ⟨mem_univ _,no⟩)
    have found := Plan.extract π f bounds (inputs := Block.inputs _) ⟨cap,use⟩
      (sat yes) d good t ((Nat.mul_le_mul_left 4 bound).trans cal.clock) acc
    unfold Plan.investigate at found
    obtain ⟨x,mem,valid⟩ := List.find?_isSome.mp found
    exact ⟨x,mem,(Block.exact_graph G out x).mp (of_decide_eq_true valid)⟩
  intro k
  obtain ⟨fair,two⟩ := searchOK k
  refine ⟨fair,?_⟩
  intro e P
  obtain ⟨valid,success⟩ := two e P
  constructor
  ·
    intro z w hit
    exact safe G out (Plan.run π f (Dialogue.truncate P r) (e z)) (valid z) w hit
  intro learns yes
  have mass := success learns (sat yes)
  have eq := count out (fun z => Plan.run π f (Dialogue.truncate P r) (e z))
  exact mass.trans_eq (congrArg (fun t : ℕ => 9*t) eq.symm)

end Direct.Probe.Grid
