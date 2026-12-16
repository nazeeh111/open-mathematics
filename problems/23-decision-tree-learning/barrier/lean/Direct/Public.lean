import Direct.Draws
import Direct.Projection

/-! A public instance and its candidate extraction, with all raw
coordinates embedded into Fin n. This file has no hardwired choice
of order, naming or placement. -/

open Finset UniformBarrier
open UniformBarrier.Validation

namespace Direct.Pointer

set_option synthInstance.maxSize 4096

abbrev Dummy (R : Type) [Fintype R] (b n : ℕ) :=
  Fin (n - (Fintype.card (Raw R b) + 1))

abbrev Space (R : Type) [Fintype R] (b n : ℕ) :=
  Padded (Raw R b) (Dummy R b n)

/-- The shape only mentions row and element types and integers.
There is no SAT witness and no small cover among the fields. -/
structure Layout (R J : Type) [Fintype R] (p D b n : ℕ) where
  order : LinearOrder R
  cluster : R → Fin p
  cap : ∀ i, (univ.filter (fun r => cluster r = i)).card ≤ D
  name : J ↪ Input (Fin b)
  index : Space R b n ≃ Fin n

variable {R J : Type} [Fintype R] [Fintype J] {b p n D : ℕ}
    (L : Layout R J p D b n) (members : J → Finset R)

def oracle (x : Input (Fin n)) : Bool :=
  letI := L.order
  balanced (Dummy R b n) (answer members L.cluster L.name) (reindex L.index x)

def recover (t : UniformBarrier.Tree (Fin n)) : List (Finset R) :=
  letI := L.order
  candidates (t.rename L.index.symm)

theorem has_layout (capacity : Fintype.card R ≤ p*D)
    (names : Fintype.card J ≤ 2^b)
    (space : Fintype.card R*b+Fintype.card R*Fintype.card R+1 ≤ n) :
    Nonempty (Layout R J p D b n) := by
  classical
  let e := Fintype.equivFin R
  obtain ⟨cl,cap⟩ := UniformBarrier.Layout.clusters D capacity
  obtain ⟨nm⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card J ≤ Fintype.card (Input (Fin b)) by simpa [Input, Fintype.card_fun] using names)
  have size : Fintype.card (Space R b n) = n := by
    simp only [Space,Dummy,Padded,Raw,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
    omega
  exact ⟨⟨LinearOrder.lift' e e.injective,cl,cap,nm,Fintype.equivFinOfCardEq size⟩⟩

omit [Fintype J] in
theorem recover_count (t : UniformBarrier.Tree (Fin n)) :
    (recover L t).length = t.leaves := by
  letI := L.order
  exact (count_candidates (t.rename L.index.symm)).trans (t.rename_size L.index.symm)

theorem oracle_balanced :
    2 * (univ.filter fun x => oracle L members x = true).card = 2^n := by
  letI := L.order
  have h := exact_balance (X := Dummy R b n) (answer members L.cluster L.name)
  rw [← reindex_count L.index, ← Fintype.card_congr (reindex L.index)] at h
  simpa only [oracle, Input, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h

theorem oracle_small {w W k : ℕ} (freq : ∀ j, (members j).card ≤ w)
    (width : w*(b+D) ≤ W) (cover : Covered members k)
    (fit : 2 * (2^k * (2^b*(1+W))^p) ≤ n) :
    ∃ t : UniformBarrier.Tree (Fin n), t.leaves ≤ n ∧ ∀ x, t.run x = oracle L members x := by
  letI := L.order
  obtain ⟨U, cost, meets⟩ := cover
  have fits := fun j => (support_size members L.cluster b L.cap freq j).trans width
  have small := exact_tree members L.cluster L.name fits L.name.injective U cost meets
  obtain ⟨t,ht,run⟩ := small.padded (Dummy R b n)
  refine ⟨t.rename L.index, (t.rename_size L.index).le.trans (ht.trans fit), ?_⟩
  intro x
  rw [UniformBarrier.Tree.rename_run]
  exact Bool.eq_iff_iff.mpr (run (reindex L.index x))

theorem oracle_extract {w W K : ℕ}
    (freq : ∀ j, (members j).card ≤ w) (width : w*(b+D) ≤ W)
    (live : ∀ j, (members j).Nonempty) (rare : 2 * Fintype.card J ≤ 2^b)
    (prec : 4*2^W < n) (t : UniformBarrier.Tree (Fin n))
    (small : 4*t.leaves ≤ 2^K) (accurate : n * errors (oracle L members) t ≤ 2^n) :
    ∃ U ∈ recover L t, U.card ≤ K ∧ ∀ j, ∃ r ∈ U, r ∈ members j := by
  letI := L.order
  let f := balanced (Dummy R b n) (answer members L.cluster L.name)
  let u := t.rename L.index.symm
  have fits := fun j => (support_size members L.cluster b L.cap freq j).trans width
  have bound : 4*u.leaves ≤ 2^K := by simpa only [u,UniformBarrier.Tree.rename_size] using small
  refine find_cover members L.cluster L.name fits live rare u bound ?_
  let bad : Input (Space R b n) → Bool := fun x => u.run x != f x
  have eq : ∀ x, bad (reindex L.index x) = (t.run x != oracle L members x) := by
    intro x
    simp [bad,u,f,oracle,UniformBarrier.Tree.rename_run,reindex]
  have ct := reindex_count L.index bad
  simp only [eq] at ct
  have total : Fintype.card (Input (Space R b n)) = 2^n := by
    rw [← Fintype.card_congr (reindex L.index)]
    simp [Input,Fintype.card_fun]
  rw [total]
  change 4 * (univ.filter fun x => bad x = true).card * 2^W < 2^n
  rw [← ct]
  let m := errors (oracle L members) t
  change 4*m*2^W < 2^n
  by_cases hm : m = 0
  · simp [hm]
  have gap := Nat.mul_lt_mul_of_pos_right prec (Nat.pos_of_ne_zero hm)
  rw [mul_right_comm] at gap
  exact gap.trans_le accurate

end Direct.Pointer
