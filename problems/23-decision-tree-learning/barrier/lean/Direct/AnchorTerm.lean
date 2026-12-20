import Direct.AnchorMass
import Direct.AnchorViews

/-! Support and top coefficient of a translated path polynomial over any field. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

variable {I K : Type} [DecidableEq I] [Field K]

def flip (a : Input I) (D : Finset I) : Input I :=
  fun i => if i ∈ D then !(a i) else a i

def term (K : Type) [Field K] (p : Pattern I) (a : Input I) : Map I K :=
  fun D => if Agrees p.1 (flip a D) p.2 then 1 else 0

def lifted (K : Type) [Field K] (t : UniformBarrier.Tree I) (a : Input I) : Map I K :=
  fun D => if t.run (flip a D) then 1 else 0

theorem term_out (p : Pattern I) (a : Input I) {U : Finset I} (i : I)
    (hi : i ∈ U) (ho : i ∉ p.1) :
    cf (term K p a) U = 0 := by
  have e : pin (term K p a) i false = term K p a := by
    funext D
    simp only [pin,setBit,term,Bool.false_eq_true,if_false]
    have h : Agrees p.1 (flip a (D.erase i)) p.2 ↔ Agrees p.1 (flip a D) p.2 := by
      constructor <;> intro m j hj
      · have ne : j ≠ i := fun e => ho (e ▸ hj)
        simpa [flip,ne] using m j hj
      have ne : j ≠ i := fun e => ho (e ▸ hj)
      simpa [flip,ne] using m j hj
    rw [h]
  simpa only [e] using (pin_in (f := term K p a) false hi)

theorem term_location {p : Pattern I} {a : Input I} {U : Finset I}
    (ne : cf (term K p a) U ≠ 0) :
    U ⊆ p.1 ∧ Agrees (p.1 \ U) a p.2 := by
  constructor
  · intro i hi
    exact Classical.byContradiction fun ho => ne (term_out p a i hi ho)
  intro i hi
  obtain ⟨hp,hu⟩ := mem_sdiff.mp hi
  by_contra miss
  apply ne
  apply sum_eq_zero
  intro X hx
  have out : i ∉ X := fun h => hu (mem_powerset.mp hx h)
  have h : ¬Agrees p.1 (flip a X) p.2 := fun e => miss (by
    simpa [flip,out] using e i hp)
  simp [term,h]

theorem term_top (p : Pattern I) (a : Input I) {U : Finset I}
    (inc : U ⊆ p.1) (ok : Agrees (p.1 \ U) a p.2) :
    cf (term K p a) U = (-1:K)^(U.card-(U \ marks p.1 p.2 a).card) := by
  let R := U \ marks p.1 p.2 a
  have uniquePoint : ∀ X ∈ U.powerset, Agrees p.1 (flip a X) p.2 ↔ X = R := by
    intro X hX
    have sub := mem_powerset.mp hX
    constructor
    · intro h
      ext i
      by_cases hu : i ∈ U
      · have hp := inc hu
        have q := h i hp
        by_cases e : i ∈ X <;> simp [flip,e] at q <;> simp [R,marks,e,hu,hp,q]
      have hx : i ∉ X := mt (@sub i) hu
      simp [R,hx,hu]
    rintro rfl i hi
    by_cases hu : i ∈ U
    · by_cases b : a i = p.2 i
      · simp [flip,R,marks,hi,hu,b]
      have m : a i = !(p.2 i) := by revert b;cases a i <;> cases p.2 i <;> simp
      simp [flip,R,marks,hi,hu,b,m]
    have c := ok i (mem_sdiff.mpr ⟨hi,hu⟩)
    simp [flip,R,hu,c]
  have hr : R ∈ U.powerset := mem_powerset.mpr sdiff_subset
  unfold cf
  rw [sum_eq_single_of_mem R hr]
  · rw [show term K p a R = 1 from if_pos ((uniquePoint R hr).mpr rfl),mul_one]
  intro X hx ne
  have no := mt (uniquePoint X hx).mp ne
  simp [term,no]

end Direct.Anchor
