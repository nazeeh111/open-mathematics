import Direct.TollPrivate

/-! Counting colorings that miss one set, with integer powers only. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Slice
set_option maxHeartbeats 360000

variable {d M l : ℕ}

theorem bernoulli_aux (x n : ℕ) :
    x^(n+1) + (n+1)*x^n ≤ (x+1)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_right (x+1) ih
    rw [pow_succ (x+1) (n+1)]
    refine le_trans ?_ h
    rw [pow_succ x (n+1)]
    rw [pow_succ x n]
    have miss := Nat.le_add_right (x^n*x*x + (n+1+1)*(x^n*x)) ((n+1)*x^n)
    exact miss.trans_eq (by ring)

theorem geometric (d : ℕ) (p : 0 < d) :
    2*(d-1)^d ≤ d^d := by
  cases d with
  | zero => omega
  | succ n =>
    rw [Nat.add_sub_cancel]
    have h := bernoulli_aux n n
    have k : n^(n+1) ≤ (n+1)*n^n := by
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    omega

theorem rare (p : 0 < d) (q : 4*M ≤ 2^l) {w : ℕ} (h : d*l ≤ w) :
    4*M*(d-1)^w ≤ d^w := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, pow_add d, ← mul_assoc, pow_mul, pow_mul d]
  apply Nat.mul_le_mul _ (Nat.pow_le_pow_left (Nat.sub_le _ _) u)
  exact (Nat.mul_le_mul_right _ q).trans
    (by rw [← mul_pow]; exact Nat.pow_le_pow_left (geometric _ p) _)

variable {X : Type} [DecidableEq X] [Fintype X]

def misses (c : Fin d) (H : Finset X) :=
  (univ : Finset (X → Fin d)).filter (fun r => ∀ x ∈ H, r x ≠ c)

theorem count_misses (c : Fin d) (H : Finset X) :
    (misses c H).card ≤ (d-1)^H.card * d^(Hᶜ).card := by
  let L := (univ : Finset (Fin d)).erase c
  let e : ↥(misses c H) → (↥H → ↥L) × (↥(Hᶜ) → Fin d) :=
    fun r => (fun x => ⟨r.val x.val, mem_erase.mpr
      ⟨(mem_filter.mp r.property).2 _ x.property,mem_univ _⟩⟩,
      fun x => r.val x.val)
  have inj : Function.Injective e := by
    intro a b eq
    apply Subtype.ext
    funext x
    by_cases h : x ∈ H
    · exact congrArg Subtype.val (congrFun (congrArg Prod.fst eq) ⟨x,h⟩)
    · exact congrFun (congrArg Prod.snd eq) ⟨x,mem_compl.mpr h⟩
  have h := Fintype.card_le_of_injective e inj
  have k : L.card = d-1 := by simp [L]
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin,k] using h

theorem rare_misses (c : Fin d) (H : Finset X) (q : 4*M ≤ 2^l)
    (h : d*l ≤ H.card) :
    4*M*(misses c H).card ≤ Fintype.card (X → Fin d) := by
  refine (Nat.mul_le_mul_left _ (count_misses c H)).trans ?_
  rw [← mul_assoc, Fintype.card_fun, Fintype.card_fin]
  have p : 0 < d := Nat.zero_lt_of_lt c.isLt
  have z : H.card + (Hᶜ).card = Fintype.card X := card_add_card_compl H
  rw [← z, pow_add]
  exact Nat.mul_le_mul_right _ (rare p q h)

end Direct.Slice
