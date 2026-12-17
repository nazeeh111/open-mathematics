import Direct.PairSearch
import Direct.PairPlan

/-! A finite operational guarantee with all parameters supplied.
The construction fixes the code and all candidate maps at a given
message length, before the predicates, their scopes and the learner. -/

open Finset Direct.Coding Direct.Parity Direct.Numeric UniformBarrier
open scoped BigOperators Classical
noncomputable section
namespace Direct.Constraints

set_option synthInstance.maxSize 6500
set_option maxHeartbeats 1600000

variable {r m c h g : ℕ}

namespace Plan

def Search (s : Plan) (m v b r : ℕ) (E : Hom m s.N) :=
  Nonempty (Decoder (s := s) E) ∧ ∀ π : Decoder (s := s) E,
    ∀ (c : ℕ), c ≤ s.H^128 → ∀ (pred : Fin c → Word m → Prop) (inputs : Fin c → Finset (Fin m)),
      Scope pred inputs s.a →
      Nonempty (Layouts (s := s) E pred) ∧ ∀ f : Layouts (s := s) E pred,
      (∀ d, 2*(univ.filter fun x => oracle f d x = true).card = 2^s.n) ∧
      ((∃ x, ∀ i, pred i x) → ∀ d, ∃ t : Answer s.n,
        t.leaves ≤ s.n ∧ ∀ x, t.run x = oracle f d x) ∧
      (∀ d t, (trials π f d t).length = t.leaves*2^s.J) ∧
      ∀ k, Nonempty (s.Bits b v k ≃ s.Tapes (Fin (2^k))) ∧
      ∀ (e : s.Bits b v k ≃ s.Tapes (Fin (2^k))) (P : Fin (2^k) → Dialogue s.n),
      (∀ z x, run π f (Dialogue.truncate P r) (e z) = some x → ∀ i, pred i x) ∧
      (Dialogue.qualifies P r → (∃ x, ∀ i, pred i x) →
       7*Fintype.card (s.Bits b v k) ≤ 9*Validation.count (fun z =>
          (run π f (Dialogue.truncate P r) (e z)).isSome))

theorem search_of_bounds {s : Plan} {b v : ℕ} {E : Hom m s.N}
    (hn : s.N = 2^v) (hh : s.H = 2^b)
    (bounds : ∀ c ≤ s.H^128, s.Bounds c)
    (code : Shape E s.l) (clock : 4*s.n^r ≤ 2^s.N) :
    s.Search m v b r E := by
  refine ⟨prepare E (bounds 0 (Nat.zero_le _)) code,?_⟩
  intro π c hc pred inputs arity
  have h := bounds c hc
  refine ⟨⟨fun d => Classical.choice (placement E pred h d)⟩,fun f =>
    ⟨balanced f,fun sat d => small_tree f h d sat,trial_count π f,?_⟩⟩
  exact fun k => ⟨fair hn hh k,adaptive π f h code arity clock⟩

end Plan

structure Calibrated (m r : ℕ) (s : Plan) (v b : ℕ) : Prop where
  field : s.H = 2^b
  size : s.N = 2^v
  arity : s.a = s.H^11
  logs : Nat.log 2 s.n * Nat.log 2 m ≤ (2*timeFactor)*m
  clock : 4*s.n^r ≤ 2^s.N
  length : s.N ≤ 32*constantFactor*m
  lo : m ≤ s.H^33
  more : 2^s.J ≤ s.n
  scope : 2^(s.z*(s.H+s.a)) ≤ s.n
  all : ∀ c ≤ s.H^128, s.Bounds c

theorem data (s : Setup m (2*r)) (width : 8*h = s.H) (parts : 2*g = s.par.g) :
    Calibrated m r (paired s h g) s.v (256*s.u) := by
  have hh : (paired s h g).H = s.H := width
  have large : 65536 ≤ s.H := by
    have := s.big
    rw [s.logH,show (65536:ℕ) = 2^16 by decide]
    exact absorb (by omega)
  have hp : 0 < s.H := by omega
  have p : 0 < s.par.n := by
    obtain ⟨d,eq⟩ := s.cal.dimension
    rw [eq]
    positivity
  refine ⟨hh.trans s.logH,s.cal.points,by rw [hh]; rfl,?_,?_,s.length,?_,?_,?_,?_⟩
  · have time := s.cal.time
    obtain ⟨d,eq⟩ := s.cal.dimension
    change Nat.log 2 (s.par.n^2)*Nat.log 2 m ≤ _
    rw [eq,← pow_mul,Nat.log_pow (by decide)]
    rw [eq,Nat.log_pow (by decide)] at time
    linarith only [time]
  · change 4*(s.par.n^2)^r ≤ 2^s.par.K
    rw [← pow_mul]
    exact (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right p
      (show 2*r ≤ leafExponent (2*r) s.par.n from Nat.le_add_right _ _))).trans s.cal.clock
  · have cost := power_room s.big rfl s.logH
    have up := s.hi
    have rate : 16*s.A ≤ s.H := by omega
    obtain ⟨E,code⟩ := s.tensor
    refine code.room.trans ?_
    change 16*s.A*s.H^32 ≤ _
    rw [hh]
    exact (Nat.mul_le_mul_right _ rate).trans_eq (by ring)
  · change 2^s.par.j ≤ s.par.n^2
    exact s.cal.resources.centerTrials.trans (by
      simpa only [pow_one] using Nat.pow_le_pow_right p (by decide : (1:ℕ) ≤ 2))
  · change 2^(s.H^13*(8*h+s.H^11)) ≤ (2^(2*(2^24*s.H^32)+1))^2
    rw [width,← pow_mul]
    apply absorb
    have lo := Nat.pow_le_pow_right hp (by decide : (14:ℕ) ≤ 32)
    have hi := Nat.pow_le_pow_right hp (by decide : (24:ℕ) ≤ 32)
    linarith only [lo,hi,Nat.zero_le (s.H^32)]
  intro c hc
  rw [hh] at hc
  exact system s width parts hc

theorem finite (r : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ (s : Plan) (v b : ℕ) (E : Hom m s.N),
      Calibrated m r s v b ∧ Shape E s.l ∧ s.Search m v b r E := by
  refine ⟨cutoff (2*r),?_⟩
  intro m big
  obtain ⟨s⟩ := setup big
  obtain ⟨h,g,width,parts⟩ := halves s
  have cal := data s width parts
  obtain ⟨E,code⟩ := s.tensor
  exact ⟨paired s h g,s.v,256*s.u,E,cal,code,
    Plan.search_of_bounds cal.size cal.field cal.all code cal.clock⟩

end Direct.Constraints
