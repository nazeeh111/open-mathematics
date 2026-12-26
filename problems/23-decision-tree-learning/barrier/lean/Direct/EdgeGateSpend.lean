import Direct.EdgeGateScan
import Direct.EdgeGateExtend

/-! Mistakes during raw tests and the cost of the final residual plan. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.GraphGate
set_option maxHeartbeats 360000

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
    {E : Finset (Finset X)} {V R T : Finset X}
    {touch : X → Finset Y} {base : Finset Y}
    {C : Finset (Profile E V touch base)} {a : Profile E V touch base → ℕ}
    {r q : ℕ}

/-- Only the one answers change the surviving profiles. -/
inductive Scan (C : Finset (Profile E V touch base)) (a : Profile E V touch base → ℕ) :
    Finset X → ℕ → Prop
  | start : Scan C a ∅ 0
  | hit {R i n} (prev : Scan C a R n)
      (drop : 2*weight C a (insert i R) ≤ weight C a R) :
      Scan C a (insert i R) (n+1)

theorem Scan.used (s : Scan C a R r) :
    2^r * weight C a R ≤ ∑ p ∈ C, 2^(a p) := by
  induction s with
  | start => simp [empty_weight]
  | hit _ h b =>
    rw [pow_succ,mul_assoc]; exact (Nat.mul_le_mul_left _ h).trans b

/-- Once no raw edge remains, every positive answer must add a
new compulsory position. -/
inductive Triggers (touch : X → Finset Y) (base : Finset Y) (R : Finset X) :
    Finset X → ℕ → Prop
  | start : Triggers touch base R R 0
  | hit {S i n} (prev : Triggers touch base R S n)
      (fresh : ¬ touch i ⊆ activate touch base S) :
      Triggers touch base R (insert i S) (n+1)

theorem Triggers.grow (t : Triggers touch base R T q) :
    R ⊆ T ∧ q ≤ (activate touch base T).card := by
  induction t with
  | start => simp
  | @hit S i n _ a h =>
    refine ⟨h.1.trans (subset_insert ..),?_⟩
    exact (Nat.succ_le_succ h.2).trans (new_trigger touch base a)

theorem Scan.retain (s : Scan C a R r) (p : Profile E V touch base)
    (mem : p ∈ C) (keep : R ⊆ p.ones) :
    2^(r+a p) ≤ ∑ j ∈ C, 2^(a j) := by
  have h : 2^(a p) ≤ weight C a R := by
    have u := single_le_sum (f := contrib a R) (fun _ _ => Nat.zero_le _) mem
    simpa only [weight,contrib,if_pos keep] using u
  rw [pow_add]; exact (Nat.mul_le_mul_left (2^r) h).trans s.used

theorem finish (s : Scan C a R r) (t : Triggers touch base R T q)
    (dom : T ⊆ V) (safe : ∀ e ∈ E, ¬ e ⊆ T)
    (all : ∀ p, p ∈ C) (d : Finset Y → ℕ)
    (load : ∀ p ∈ C, d p.active + p.active.card ≤ a p) :
    2^(r+q+d (activate touch base T)) ≤ ∑ p ∈ C, 2^(a p) := by
  obtain ⟨p,h,j⟩ := extend_ones touch base dom safe
  have l := load p (all p)
  rw [j] at l
  have u := t.grow
  refine le_trans ?_ (s.retain p (all p) (u.1.trans h))
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem last_hit (s : Scan C a R r) (dom : R ⊆ V) (safe : ∀ e ∈ E, ¬ e ⊆ R)
    (all : ∀ p, p ∈ C) : 2^(r+1) ≤ 2*∑ p ∈ C, 2^(a p) := by
  obtain ⟨p,h,_⟩ := extend_ones touch base dom safe
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide)
    (Nat.le_add_right r (a p))).trans (s.retain p (all p) h))

end Direct.GraphGate
