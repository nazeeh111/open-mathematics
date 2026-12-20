import Direct.PairProtocol

/-! Simulate two adaptive strategies using a fixed target. The randomness
is a product of finite uniform spaces of power-of-two cardinality. -/

open Finset Direct.Coding Direct.Parity UniformBarrier UniformBarrier.Validation
open scoped BigOperators Classical
noncomputable section
namespace Direct.Constraints

set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1400000

theorem combine {X Y : Type} [Fintype X] [Fintype Y] (p : X × Y → Bool) (bad : Finset X)
    (rare : 8*bad.card ≤ Fintype.card X)
    (ok : ∀ x ∉ bad, 8*Fintype.card Y ≤ 9*UniformBarrier.Validation.count (fun y => p (x,y))) :
    7*Fintype.card (X × Y) ≤ 9*UniformBarrier.Validation.count p := by
  let w := fun x => UniformBarrier.Validation.count (fun y => p (x,y))
  have h := sum_le_sum (s := badᶜ) (fun x hx => ok x (mem_compl.mp hx))
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, ← Finset.mul_sum] at h
  have sub := sum_le_sum_of_subset_of_nonneg (f := w) (subset_univ badᶜ)
    (fun _ _ _ => Nat.zero_le _)
  have sz := card_compl_add_card bad
  rw [Fintype.card_prod,count_prod]
  linarith only [h,sub,Nat.mul_le_mul_right (Fintype.card Y) rare,
    congrArg (fun x => x * Fintype.card Y) sz]

namespace Plan

variable (s : Plan)

abbrev Tapes (A : Type) := s.Sample × A × A
def coins (b v k : ℕ) :=
  v*s.H*(2*s.g) + b*s.len*2^s.H + (v+1)*(512*s.J)*s.H*(2*s.g) + k + k
abbrev Bits (b v k : ℕ) := Fin (2^s.coins b v k)

variable {s} {m c k v b r : ℕ} {A : Type}
    {E : Hom m s.N} {pred : Fin c → Word m → Prop}

theorem fair (hn : s.N = 2^v) (hh : s.H = 2^b) (k : ℕ) :
    Nonempty (s.Bits b v k ≃ s.Tapes (Fin (2^k))) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  simp only [Bits,Tapes,Sample,Ω,Primary,Count.Draw,Count.BlockPoints,Count.Enc,ParityDraw,
    Family,Parity.Block,Parity.Draw,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Bit,
    ZMod.card,Fintype.card_bool,coins,H]
  unfold H at hh
  rw [hn,hh,← pow_succ 2 v]
  simp only [← pow_mul,← pow_add,mul_assoc,add_assoc]

variable (π : Decoder (s := s) E) (place : Layouts (s := s) E pred) (L : Learner s.n A)

def attempt (d : s.Sample) (a : A) :=
  investigate π place d (L (oracle place d) a)

def run (z : s.Tapes A) :=
  attempt π place L z.1 z.2.1 <|> attempt π place L z.1 z.2.2

theorem correct (z : s.Tapes A) {x} (found : run π place L z = some x) : ∀ i, pred i x := by
  unfold run at found
  cases e : attempt π place L z.1 z.2.1 with
  | none =>
    rw [e] at found
    exact verified π place _ _ found
  | some y =>
    rw [e] at found
    exact verified π place _ _ (e.trans found)

theorem either_test {X : Type} (v w : Option X) :
    (v <|> w).isSome = (v.isSome || w.isSome) := by
  cases v <;> rfl

variable [Fintype A]

theorem single (h : s.Bounds c) {inputs : Fin c → Finset (Fin m)}
    (arity : Scope pred inputs s.a) (sat : ∃ x, ∀ i, pred i x)
    (learn : Learns L) (cap : ∀ f a, 4*(L f a).leaves ≤ 2^s.N)
    (d : s.Sample) (hd : valid (s := s) E d) :
    2*Fintype.card A ≤ 3*UniformBarrier.Validation.count (fun a => (attempt π place L d a).isSome) := by
  have ok := learn _ (balanced place d) (small_tree place h d sat)
  refine LE.le.trans ok (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro a ha
  exact mem_filter.mpr ⟨mem_univ _,extract π place h arity sat d hd _ (cap _ a)
    (mem_filter.mp ha).2⟩

theorem success (h : s.Bounds c) (code : Shape E s.l)
    {inputs : Fin c → Finset (Fin m)} (arity : Scope pred inputs s.a)
    (sat : ∃ x, ∀ i, pred i x) (learn : Learns L) (cap : ∀ f a, 4*(L f a).leaves ≤ 2^s.N) :
    7*Fintype.card (s.Tapes A) ≤ 9*UniformBarrier.Validation.count (fun z => (run π place L z).isSome) := by
  apply combine _ _ (bad E h code)
  intro d hd
  have event : valid (s := s) E d := by
    by_contra no
    exact hd (mem_filter.mpr ⟨mem_univ _,no⟩)
  simpa only [run,either_test,twice] using
    two_tries _ (single π place L h arity sat learn cap d event)

theorem adaptive (h : s.Bounds c) (code : Shape E s.l)
    {inputs : Fin c → Finset (Fin m)} (arity : Scope pred inputs s.a)
    (clock : 4*s.n^r ≤ 2^s.N)
    (e : s.Bits b v k ≃ s.Tapes (Fin (2^k))) (P : Fin (2^k) → Dialogue s.n) :
    (∀ z x, run π place (Dialogue.truncate P r) (e z) = some x → ∀ i, pred i x) ∧
    (Dialogue.qualifies P r → (∃ x, ∀ i, pred i x) →
      7*Fintype.card (s.Bits b v k) ≤
        9*UniformBarrier.Validation.count (fun z => (run π place (Dialogue.truncate P r) (e z)).isSome)) := by
  let L := Dialogue.truncate P r
  refine ⟨fun z _ => correct π place L (e z),fun qualifies sat => ?_⟩
  rw [Fintype.card_congr e,Parameters.fair_count e (fun z => (run π place L z).isSome)]
  have pos : 0 < s.n := (Nat.zero_le _).trans_lt h.precision
  exact success π place L h code arity sat (Dialogue.retained P r qualifies)
    (fun f a => (Nat.mul_le_mul_left 4 (Dialogue.bounded P r pos f a)).trans clock)

end Plan
end Direct.Constraints
