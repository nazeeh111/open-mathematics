import Direct.Protocol

/-! The search uses two independent learner tapes and the same public
instance. A failed draw can affect success but can never manufacture a
satisfying message. All estimates below are exact finite counts. -/

open Finset UniformBarrier UniformBarrier.Validation
open scoped Classical
noncomputable section

namespace Direct

private theorem first_verified {X : Type} {P : X → Prop} {v w : Option X}
    (left : ∀ x, v = some x → P x) (right : ∀ x, w = some x → P x)
    {x : X} (found : (v <|> w) = some x) : P x := by
  cases v with
  | none => exact right x found
  | some t => exact left x found

private theorem at_least_one {X : Type} (v w : Option X) :
    (v <|> w).isSome = (v.isSome || w.isSome) := by
  cases v <;> rfl

theorem two_tries {A : Type} [Fintype A] (p : A → Bool)
    (single : 2 * Fintype.card A ≤ 3 * count p) :
    8 * Fintype.card (A × A) ≤ 9 * count (twice p) := by
  have fail : 3 * count (fun a => !p a) ≤ Fintype.card A := by
    linarith only [count_complement p, single]
  rw [Fintype.card_prod]
  linarith only [Nat.pow_le_pow_left fail 2, double_count p]

theorem average_tries {A B : Type} [Fintype A] [Fintype B]
    (p : B × A → Bool) (bad : Finset B)
    (small : 12 * bad.card ≤ Fintype.card B)
    (ok : ∀ b ∉ bad, 8 * Fintype.card A ≤ 9 * count (fun a => p (b,a))) :
    22 * Fintype.card (B × A) ≤ 27 * count p := by
  let w := fun b => count (fun a => p (b,a))
  have h := sum_le_sum (s := badᶜ) (fun b hb => ok b (mem_compl.mp hb))
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, ← Finset.mul_sum] at h
  have sub := sum_le_sum_of_subset_of_nonneg (f := w) (subset_univ badᶜ)
    (fun _ _ _ => Nat.zero_le _)
  have sz := card_compl_add_card bad
  rw [Fintype.card_prod,count_prod]
  linarith only [h,sub,Nat.mul_le_mul_right (Fintype.card A) small,
    congrArg (fun x => x * Fintype.card A) sz]

namespace Parameters

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {s : Parameters} {m c : ℕ} {E : s.Vectors m} {cs : Fin c → Clause (Fin m)}
    {A : Type} [Fintype A]

abbrev Tapes (s : Parameters) (A : Type) := s.Ω × (A × A)

namespace Protocol

variable (π : Protocol E cs) (L : Learner s.n A)

def attempt (d : s.Ω) (a : A) :=
  π.investigate d (L (π.oracle d) a)

def run (z : s.Tapes A) :=
  π.attempt L z.1 z.2.1 <|> π.attempt L z.1 z.2.2

omit [Fintype A] in
theorem no_false_witness (z : s.Tapes A) {x} (found : π.run L z = some x) :
    ∀ i, Sat (cs i) x :=
  first_verified (P := fun y => ∀ i, Sat (cs i) y)
    (fun _ => π.verified _ _) (fun _ => π.verified _ _) found

theorem positive (h : s.Margins c) (sat : ∃ x, ∀ i, Sat (cs i) x)
    (learn : Learns L) (capped : ∀ f a, 4*(L f a).leaves ≤ 2^s.K)
    (d : s.Ω) (hd : good d) :
    2 * Fintype.card A ≤ 3 * count (fun a => (π.attempt L d a).isSome) := by
  have ok := learn _ (π.balanced d) (π.realizes h d sat)
  refine LE.le.trans ok (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro a ha
  exact mem_filter.mpr ⟨mem_univ _,π.extract h sat d hd _ (capped _ a) (mem_filter.mp ha).2⟩

/-- The only restriction on the number of leaves comes from the
clock. No evaluation of the learner's true error is performed. -/
theorem search_success (h : s.Margins c) (sat : ∃ x, ∀ i, Sat (cs i) x)
    (learn : Learns L) (capped : ∀ f a, 4*(L f a).leaves ≤ 2^s.K) :
    22 * Fintype.card (s.Tapes A) ≤ 27 * count (fun z => (π.run L z).isSome) := by
  apply average_tries _ _ (bad_draws h)
  intro d hd
  have event : good d := by
    by_contra no
    exact hd (mem_filter.mpr ⟨mem_univ _,no⟩)
  simpa only [run,at_least_one,twice] using
    two_tries _ (π.positive L h sat learn capped d event)

end Protocol

theorem fair_size {a b k : ℕ} (hn : s.N = 2^a) (hh : s.H = 2^b) :
    Fintype.card (s.Tapes (Fin (2^k))) =
      2^(a*s.H*s.g + b*s.len*2^s.H + k + k) := by
  simp only [Tapes,Ω,Count.Draw,Count.BlockPoints,Count.Enc,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,Bit,ZMod.card]
  rw [hn,hh]
  simp only [← pow_mul,pow_add,mul_assoc]

/-- Any enumeration of the product space by a fixed number of fair
bits gives the same success count. -/
theorem fair_count {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (p : Y → Bool) :
    count (fun x => p (e x)) = count p := by
  unfold count
  exact card_bij' (fun x _ => e x) (fun y _ => e.symm y)
    (fun x h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩)
    (fun y h => mem_filter.mpr ⟨mem_univ _, by simpa only [e.apply_symm_apply] using (mem_filter.mp h).2⟩)
    (fun x _ => e.symm_apply_apply x) (fun y _ => e.apply_symm_apply y)

abbrev SeedSpace (s : Parameters) (a b k : ℕ) :=
  Fin (2^(a*s.H*s.g + b*s.len*2^s.H + k + k))

theorem fair_enum {a b k : ℕ} (hn : s.N = 2^a) (hh : s.H = 2^b) :
    Nonempty (s.SeedSpace a b k ≃ s.Tapes (Fin (2^k))) :=
  ⟨Fintype.equivOfCardEq (by rw [fair_size hn hh]; exact Fintype.card_fin _)⟩

theorem fair_search {a b k r : ℕ} (h : s.Margins c)
    (clock : 4*s.n^r ≤ 2^s.K)
    (π : Protocol E cs) (e : s.SeedSpace a b k ≃ s.Tapes (Fin (2^k)))
    (L : Learner s.n (Fin (2^k))) (learn : Learns L) (cap : Capped L r) :
    (∀ z x, π.run L (e z) = some x → ∀ i, Sat (cs i) x) ∧
    ((∃ x, ∀ i, Sat (cs i) x) →
      22 * Fintype.card (s.SeedSpace a b k) ≤
        27 * count (fun z => (π.run L (e z)).isSome)) := by
  refine ⟨fun z _ => π.no_false_witness L (e z), fun sat => ?_⟩
  rw [Fintype.card_congr e, fair_count e (fun z => (π.run L z).isSome)]
  exact π.search_success L h sat learn (fun f v => (Nat.mul_le_mul_left 4 (cap f v)).trans clock)

end Parameters
end Direct
