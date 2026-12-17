import Direct.RawSlice

/-!
Scanning all output terms or all falsified-clause patterns does not
require recognizing which of them certify a raw zero. Every candidate
uses just the pattern specified in the output.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Normal
open Direct.Pointer

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {R J : Type} [Fintype R] [Fintype J] {b p n D : ℕ}
    (L : Layout R J p D b n) (members : J → Finset R)

def charged (t : Box (Fin n)) : Finset R :=
  letI := L.order
  (pins L.index t).image (Pointer.charge (raw L.index t.value))

def scan (h : Form (Fin n)) := h.terms.map (charged L)

omit [Fintype J] in
theorem scan_length (h : Form (Fin n)) : (scan L h).length = h.terms.length :=
  List.length_map _

omit [Fintype J] in
theorem charged_bound (t : Box (Fin n)) : (charged L t).card ≤ t.keys.card := by
  letI := L.order
  exact card_image_le.trans (pin_count L.index t)

theorem capture {w W K : ℕ}
    (freq : ∀ j, (members j).card ≤ w) (width : w*(b+D) ≤ W)
    (live : ∀ j, (members j).Nonempty) (rare : 2 * Fintype.card J ≤ 2^b)
    (prec : 8*2^W ≤ n) (h : Form (Fin n))
    (small : 8*h.terms.length ≤ 2^K)
    (good : n * (mistakes h (oracle L members)).card ≤ 2^n) :
    ∃ U ∈ scan L h, U.card ≤ K ∧ ∀ j, ∃ r ∈ U, r ∈ members j := by
  letI := L.order
  let f := Pointer.answer members L.cluster L.name
  let e := L.index
  let U := fun x => f (raw e x)
  have size := fun j => (support_size members L.cluster b L.cap freq j).trans width
  have many := slice_mass e f h.label (zeros members L.cluster L.name live rare)
  have sensitive_cap : ∀ y, U y = true → (sensitive U y).card ≤ W := by
    refine bit_bound e f ?_
    intro a ha
    obtain ⟨j,hj⟩ := (answer_spec members L.cluster L.name a).mp ha
    refine ⟨_,size j,?_⟩
    intro y agree
    exact (answer_spec members L.cluster L.name y).mpr
      ⟨j,fun i hi => (agree i hi).trans (hj i hi)⟩
  have acc : 8*2^W*(mistakes h (fun x => U x != x (select e))).card ≤
      Fintype.card (Input (Fin n)) := by
    rw [show Fintype.card (Input (Fin n)) = 2^n by simp [Input,Fintype.card_fun]]
    exact (Nat.mul_le_mul_right _ prec).trans good
  obtain ⟨t,ht,cap,cert,x,on,s⟩ := pure_box h U (select e) many sensitive_cap small acc
  refine ⟨charged L t,List.mem_map.mpr ⟨t,ht,rfl⟩,(charged_bound L t).trans cap,?_⟩
  intro j
  apply Classical.byContradiction
  intro miss
  have lost : ∀ r ∈ (pins e t).image (Pointer.charge (raw e t.value)), r ∉ members j :=
    fun r hr yes => miss ⟨r,hr,yes⟩
  obtain ⟨S,_,a,same,one⟩ := Pointer.force members L.cluster L.name (size j) lost
  obtain ⟨y,yes,bit,data⟩ := realize_box e t on same
  have no := cert y yes (bit.trans s)
  unfold U at no
  rw [data] at no
  exact Bool.false_ne_true (no.symm.trans (one a (fun _ _ => rfl)))

end Direct.Normal
