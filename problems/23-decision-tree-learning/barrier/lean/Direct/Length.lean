import Direct.Chain
import Direct.Dialogue

/-!
Search on formulas measured by literal count. The last inequality
uses only natural numbers, so no approximation to a real logarithm
or a fractional power is needed. It compares any fixed polynomial
in n and L with the rate in the SAT hypothesis. It does not assert
a machine running time for any mathematical function.
-/

open Finset UniformBarrier UniformBarrier.Validation
open scoped Classical
noncomputable section
namespace Direct.Chain
open Numeric

set_option synthInstance.maxSize 7000
set_option maxHeartbeats 2000000

theorem square_price {a : ℕ} (ha : 5 ≤ a) : (a+1)*a ≤ 2^a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [pow_succ]
    nlinarith only [ha, ih]

/-- A strict upper bound by the length hypothesis's rate for a
clock bounded by an arbitrary fixed power of the product n L. -/
def Below (L n d : ℕ) : Prop :=
  ∃ w : ℕ, (n*L)^d ≤ 2^w ∧ w^4 * (Nat.log 2 L + 1)^3 < L^4

theorem compare {L w a C : ℕ} (pos : 0 < L) (bound : w*a ≤ C*L)
    (big : 8*C^4 < a) : w^4 * (a+1)^3 < L^4 := by
  have power : (a+1)^3 ≤ (2*a)^3 := Nat.pow_le_pow_left (by omega) _
  apply Nat.lt_of_mul_lt_mul_right (a := a)
  calc
    _ ≤ w^4 * (2*a)^3 * a := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ power)
    _ = 8*(w*a)^4 := by ring
    _ ≤ 8*(C*L)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)
    _ = L^4*(8*C^4) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left big (Nat.pow_pos pos)

theorem price {L n d T : ℕ} (pos : 0 < L) (hn : ∃ b : ℕ, n = 2^b)
    (clock : Nat.log 2 n * Nat.log 2 L ≤ T * L)
    (ha : 5 ≤ Nat.log 2 L)
    (large : 8*((T+1)*d)^4 < Nat.log 2 L) :
    Below L n d := by
  obtain ⟨b,rfl⟩ := hn
  rw [Nat.log_pow (by decide)] at clock
  let a := Nat.log 2 L
  refine ⟨(b+(a+1))*d,?_,?_⟩
  · rw [pow_mul,pow_add]
    have upper : L ≤ 2^(a+1) := (Nat.lt_pow_succ_log_self (by decide) L).le
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ upper) d
  have term : (a+1)*a ≤ L := (square_price ha).trans (Nat.pow_log_le_self _ pos.ne')
  apply compare pos _ large
  calc
    (b+(a+1))*d*a = (b*a+(a+1)*a)*d := by ring
    _ ≤ (T*L+L)*d := Nat.mul_le_mul_right _ (Nat.add_le_add clock term)
    _ = (T+1)*d*L := by ring

variable {L r v b a : ℕ} {s : Parameters} {E : s.Vectors (2*L+1)}

theorem scale_length (scale : Scale (2*L+1) r s v b a) (pos : 0 < L) :
    Nat.log 2 s.n * Nat.log 2 L ≤ (timeFactor * 3) * L := by
  calc
    _ ≤ Nat.log 2 s.n * Nat.log 2 (2*L+1) :=
      Nat.mul_le_mul_left _ (Nat.log_mono_right (by omega))
    _ ≤ timeFactor * (2*L+1) := scale.time
    _ ≤ timeFactor * (3*L) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := (Nat.mul_assoc _ _ _).symm

variable (F : Formula L) (e : Numbering F)

/-- Each trial returns an assignment to the original variables. -/
def search (π : Parameters.Protocol E (compiled F e)) {k : ℕ}
    (P : Fin (2^k) → Dialogue s.n) (r : ℕ) (z : s.Tapes (Fin (2^k))) :
    Option (Fin L → Bit) :=
  (π.run (Dialogue.truncate P r) z).map (decode F e)

def Solves (E : s.Vectors (2*L+1)) (F : Formula L) (e : Numbering F)
    (r v b : ℕ) : Prop :=
  Nonempty (Parameters.Protocol E (compiled F e)) ∧
  ∀ π : Parameters.Protocol E (compiled F e), ∀ k : ℕ,
    Nonempty (s.SeedSpace v b k ≃ s.Tapes (Fin (2^k))) ∧
    ∀ u : s.SeedSpace v b k ≃ s.Tapes (Fin (2^k)),
    ∀ P : Fin (2^k) → Dialogue s.n,
      (∀ z x, search F e π P r (u z) = some x → Holds F x) ∧
      (Dialogue.qualifies P r → (∃ x, Holds F x) →
        22 * Fintype.card (s.SeedSpace v b k) ≤
          27 * count (fun z => (search F e π P r (u z)).isSome))

theorem transfer (h : Parameters.Interactive E (compiled F e) r v b) :
    Solves E F e r v b := by
  refine ⟨h.1, fun π k => ?_⟩
  obtain ⟨fair,replay⟩ := h.2 π k
  refine ⟨fair, fun u P => ?_⟩
  obtain ⟨valid,many⟩ := replay u P
  constructor
  · intro z x hit
    unfold search at hit
    cases result : π.run (Dialogue.truncate P r) (u z) with
    | none => simp [result] at hit
    | some y =>
      rw [result] at hit
      change some (decode F e y) = some x at hit
      have point := Option.some.inj hit
      rw [← point]
      exact project F e y (valid z _ result)
  · rintro good ⟨x,hx⟩
    have sat := lift F e x hx
    have events : (fun z => (search F e π P r (u z)).isSome) =
        (fun z => (π.run (Dialogue.truncate P r) (u z)).isSome) := by
      funext z
      unfold search
      cases π.run (Dialogue.truncate P r) (u z) <;> rfl
    rw [events]
    exact many good ⟨_,sat⟩

end Direct.Chain
