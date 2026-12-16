import Direct.Resources
import Direct.Search

/-! Choose one set of dimensions before the formula and the algorithm.
The number of clauses need only be bounded after deleting duplicates. -/

open Finset UniformBarrier UniformBarrier.Validation
open scoped Classical
noncomputable section

namespace Direct
open Numeric

/-- This permits every polynomial output clock, and an additional
factor with exponent proportional to the second logarithm. -/
def leafExponent (r n : ℕ) := r + Nat.log 2 (Nat.log 2 n) / 2^28

theorem large_clock {r A b H : ℕ} (large : 26 ≤ b) (form : H = 2^b)
    (lo : b ≤ A) (fits : 2^24*(r+1) ≤ A) :
    4 * (2^(2*(2^24*H^32)+1))^(leafExponent r (2^(2*(2^24*H^32)+1))) ≤
      2^(16*A*H^32) := by
  let d := 2*(2^24*H^32)+1
  have hp : 0 < H := by rw [form]; exact Nat.pow_pos (by decide)
  have pos : 0 < H^32 := Nat.pow_pos hp
  have upper : d ≤ 2^26*H^32 := by unfold d; omega
  have expo : 2^26*H^32 = 2^(26+b*32) := by rw [form,pow_add 2 26,pow_mul 2 b 32]
  have dbl := Nat.log_mono_right (b := 2) (upper.trans_eq expo)
  rw [Nat.log_pow (by decide)] at dbl
  let x := leafExponent r (2^d)
  have fit : 2^26*(x+1) ≤ 16*A := by
    unfold x leafExponent
    rw [Nat.log_pow (by decide)]
    omega
  change 4 * (2^d)^x ≤ _
  rw [show (4:ℕ) = 2^2 by decide,← pow_mul,← pow_add]
  apply absorb
  linarith only [Nat.mul_le_mul_right (H^32) fit,Nat.mul_le_mul_right x upper,pos]

structure Scale (m r : ℕ) (s : Parameters) (v b a : ℕ) : Prop where
  field : 7 ≤ b
  points : s.N = 2^v
  order : s.H = 2^b
  dimension : ∃ d : ℕ, s.n = 2^d
  time : Nat.log 2 s.n * Nat.log 2 m ≤ timeFactor*m
  resources : Sizes m s
  capacity : m ≤ b * (2^(b-7))^32
  length : s.N = 16*a*s.H^32
  rate : b < 2*a
  radius : 128*s.e ≤ s.N
  support : s.H*(16*a) ≤ s.l
  clock : 4*s.n^(leafExponent r s.n) ≤ 2^s.K
  all : ∀ c, c ≤ (2*m)^3 → s.Margins c

theorem calibrate {r m : ℕ} (big : cutoff r ≤ m) :
    ∃ (s : Parameters) (v b a : ℕ), Scale m r s v b a := by
  obtain ⟨u,strong,fit,upper⟩ := choose_u big
  unfold base at strong
  have hu : 1024 ≤ u := by omega
  let b := 256*u
  have hb : 7 ≤ b := by unfold b; omega
  let H := 2^b
  obtain ⟨j,L,lo,hi,div⟩ := round_inner (show 2 ≤ b by omega)
  let A := 2^j
  let s := config u H A L
  refine ⟨s,4+j+b*32,b,A,hb,?_,rfl,⟨_,rfl⟩,time_bound fit upper,
    schedule_sizes hu rfl lo hi div fit,fit,rfl,?_,
    Nat.mul_div_le _ _,le_rfl,?_,fun c hc => margins hu rfl lo hi div (clause_bound hu fit hc)⟩
  · change 16*2^j*(2^b)^32 = 2^(4+j+b*32)
    rw [pow_add 2 (4+j),pow_add 2 4,pow_mul 2 b 32]
    rfl
  · change b < 2*2^j
    omega
  apply large_clock (b := b) (by unfold b; omega) (H := H) rfl lo
  change 2^24*(r+1) ≤ 2^j
  unfold b at lo
  omega

namespace Parameters

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {r m c v b a : ℕ} {s : Parameters}

/-- The operational conclusion uses actual lists of trial assignments,
one fixed oracle per draw, and a product of fair tapes. It quantifies
over every layout and every valid decoder, not just the existence proof
by finite choice. No promise is made on unsuccessful learner tapes. -/
def Works (E : s.Vectors m) (cs : Fin c → Clause (Fin m)) (r v b : ℕ) : Prop :=
  Nonempty (Protocol E cs) ∧ ∀ π : Protocol E cs,
  (∀ d, 2 * (univ.filter fun x => π.oracle d x = true).card = 2^s.n) ∧
  ((∃ x, ∀ i, Sat (cs i) x) → ∀ d, ∃ t : UniformBarrier.Tree (Fin s.n),
      t.leaves ≤ s.n ∧ ∀ x, t.run x = π.oracle d x) ∧
  (∀ d t, (trials (π.matrix d) (Pointer.recover (π.place d) t)).length = t.leaves * 2^s.j) ∧
  ∀ k : ℕ, Nonempty (s.SeedSpace v b k ≃ s.Tapes (Fin (2^k))) ∧
    ∀ e : s.SeedSpace v b k ≃ s.Tapes (Fin (2^k)),
      ∀ L : Learner s.n (Fin (2^k)),
        (∀ z x, π.run L (e z) = some x → ∀ i, Sat (cs i) x) ∧
        (Learns L → Capped L r → (∃ x, ∀ i, Sat (cs i) x) →
          22 * Fintype.card (s.SeedSpace v b k) ≤
            27 * count (fun z => (π.run L (e z)).isSome))

theorem following (scale : Scale m r s v b a) {E : s.Vectors m}
    (code : Correctable E) (few : c ≤ (2*m)^3) (cs : Fin c → Clause (Fin m)) :
    Works E cs (leafExponent r s.n) v b := by
  have h := scale.all c few
  refine ⟨prepare E cs h code, fun π =>
    ⟨π.balanced,fun sat d => π.realizes h d sat,π.candidates_count,?_⟩⟩
  intro k
  refine ⟨fair_enum scale.points scale.order,?_⟩
  intro e L
  exact ⟨fun z _ => π.no_false_witness L (e z),
    fun learn cap => (fair_search h scale.clock π e L learn cap).2⟩

end Parameters
end Direct
