import Barrier.Cube

/-! A second reduction from a learner to a tester. Validate an explicit
tree on fresh uniform inputs, without computing its error exactly. -/

open Finset
open scoped BigOperators

namespace UniformBarrier.Validation

private theorem miss_upper {g e m : ℕ} (total : g + e = m) (t : ℕ) :
    m * m^t ≤ m * g^t + t * e * m^t := by
  have gm : g ≤ m := by omega
  induction t
  · simp
  rename_i t ih
  rw [pow_succ, pow_succ g]
  linarith only [Nat.mul_le_mul_right m ih, congrArg (fun x => m * g^t * x) total,
    Nat.mul_le_mul_left (m*e) (Nat.pow_le_pow_left gm t)]

private theorem hit_lower {g e m : ℕ} (total : g + e = m) (t : ℕ) :
    (m + t*e)*g^t ≤ m*m^t := by
  have gm : g ≤ m := by omega
  induction t
  · simp
  rename_i t ih
  rw [pow_succ, pow_succ m]
  linarith only [Nat.mul_le_mul_right m ih, congrArg (fun x => m * g^t * x) total,
    Nat.mul_le_mul_left ((t+1)*e*g^t) gm]

private theorem pass_often {g e m t : ℕ} (pos : 0 < m)
    (total : g + e = m) (ok : 16*t*e ≤ m) :
    15*m^t ≤ 16*g^t := by
  apply Nat.le_of_mul_le_mul_left _ pos
  linarith only [miss_upper total t, Nat.mul_le_mul_right (m^t) ok]

private theorem pass_rarely {g e m t : ℕ} (pos : 0 < m)
    (total : g + e = m) (far : 16*m ≤ t*e) :
    16*g^t ≤ m^t := by
  apply Nat.le_of_mul_le_mul_left _ pos
  linarith only [hit_lower total t, Nat.mul_le_mul_right (g^t) far, Nat.zero_le (m*g^t)]

variable {I : Type} [Fintype I] [DecidableEq I]

def errors (f : Input I → Bool) (T : Tree I) : ℕ :=
  (univ.filter fun x => (T.run x != f x) = true).card

def passes {t : ℕ} (f : Input I → Bool) (T : Tree I) (v : Fin t → Input I) : Bool :=
  decide (∀ i, T.run (v i) = f (v i))

theorem pass_count (f : Input I → Bool) (T : Tree I) (t : ℕ) :
    (univ.filter fun v : Fin t → Input I => passes f T v = true).card =
      (univ.filter fun x => T.run x = f x).card ^ t := by
  let hit := fun x => if T.run x = f x then (1:ℕ) else 0
  have one : ∑ x, hit x = (univ.filter fun x => T.run x = f x).card :=
    (card_filter _ _).symm
  have allHits : ∀ v : Fin t → Input I,
      (∏ i, hit (v i)) = if passes f T v = true then (1:ℕ) else 0 := by
    intro v
    simp [hit, Finset.prod_boole, passes]
  rw [card_filter]
  have fact := Fintype.prod_sum (fun (_ : Fin t) (x : Input I) => hit x)
  simpa only [one, allHits, Finset.prod_const, card_univ, Fintype.card_fin] using fact.symm

theorem partition (f : Input I → Bool) (T : Tree I) :
    (univ.filter fun x => T.run x = f x).card + errors f T = Fintype.card (Input I) := by
  simpa [errors] using filter_card_add_filter_neg_card_eq_card
    (s := (univ : Finset (Input I))) (fun x => T.run x = f x)

variable {n t r : ℕ}
abbrev ValidationSet (n t : ℕ) := Fin t → Input (Fin n)

theorem yes_pass (f : Input (Fin n) → Bool) (T : Tree (Fin n)) (steps : n = 16*t)
    (ok : n * errors f T ≤ 2^n) :
    15 * Fintype.card (ValidationSet n t) ≤
      16 * (univ.filter fun v : ValidationSet n t => passes f T v = true).card := by
  have eq : Fintype.card (Input (Fin n)) = 2^n := by simp [Input, Fintype.card_fun]
  rw [pass_count, Fintype.card_fun, Fintype.card_fin]
  apply pass_often Fintype.card_pos (partition f T)
  rwa [← steps, eq]

theorem no_pass (f : Input (Fin n) → Bool) (T : Tree (Fin n)) (steps : n = 16*t)
    (far : 256 * 2^n < n * errors f T) :
    16 * (univ.filter fun v : ValidationSet n t => passes f T v = true).card ≤
      Fintype.card (ValidationSet n t) := by
  have eq : Fintype.card (Input (Fin n)) = 2^n := by simp [Input, Fintype.card_fun]
  rw [pass_count, Fintype.card_fun, Fintype.card_fin]
  apply pass_rarely Fintype.card_pos (partition f T)
  linarith only [far, eq, congrArg (fun z => z * errors f T) steps]

variable {A B : Type} [Fintype A] [Fintype B]

def count (p : A → Bool) := (univ.filter fun a => p a = true).card

theorem count_prod (p : A × B → Bool) :
    count p = ∑ a, count (fun b => p (a,b)) := by
  simp only [count, card_filter, Fintype.sum_prod_type]

theorem count_complement (p : A → Bool) :
    count p + count (fun a => !p a) = Fintype.card A := by
  simpa [count] using filter_card_add_filter_neg_card_eq_card
    (s := (univ : Finset A)) (fun a => p a = true)

theorem count_cap (p : A → Bool) : count p ≤ Fintype.card A := by
  exact card_le_univ _

/-- Fixing the learner's coins and a total membership oracle determines
one output. Adaptive access imposes no further restriction on this map.
Represent invalid output or a timeout by a fixed one-leaf tree. -/
abbrev Learner (n : ℕ) (A : Type) := (Input (Fin n) → Bool) → A → Tree (Fin n)

abbrev Seed (A : Type) (n t : ℕ) := A × ValidationSet n t

def trial (L : Learner n A) (f : Input (Fin n) → Bool) (z : Seed A n t) : Bool :=
  passes f (L f z.1) z.2

def accurate (L : Learner n A) (f : Input (Fin n) → Bool) : Prop :=
  2 * Fintype.card A ≤ 3 * (univ.filter fun a => n * errors f (L f a) ≤ 2^n).card

theorem yes_trial (L : Learner n A) (f : Input (Fin n) → Bool)
    (steps : n = 16*t) (learn : accurate L f) :
    5 * Fintype.card (Seed A n t) ≤ 8 * count (trial (t := t) L f) := by
  let V := Fintype.card (ValidationSet n t)
  let S := univ.filter fun a => n * errors f (L f a) ≤ 2^n
  let w := fun a => count (fun v : ValidationSet n t => passes f (L f a) v)
  have accepted : ∀ a ∈ S, 15*V ≤ 16*w a := fun a ha =>
    yes_pass f (L f a) steps (mem_filter.mp ha).2
  have h := sum_le_sum accepted
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, ← Finset.mul_sum] at h
  have sub := sum_le_sum_of_subset_of_nonneg (f := w) (subset_univ S)
    (fun _ _ _ => Nat.zero_le _)
  change 2 * Fintype.card A ≤ 3 * S.card at learn
  rw [Fintype.card_prod, count_prod]
  change 5*(Fintype.card A*V) ≤ 8 * ∑ a, w a
  linarith only [h, sub, Nat.mul_le_mul_right V learn]

theorem no_trial (L : Learner n A) (f : Input (Fin n) → Bool)
    (steps : n = 16*t) (bad : ∀ a, 256*2^n < n * errors f (L f a)) :
    16 * count (trial (t := t) L f) ≤ Fintype.card (Seed A n t) := by
  rw [Fintype.card_prod, count_prod, Finset.mul_sum]
  simpa only [count, trial, sum_const, nsmul_eq_mul, Nat.cast_id, card_univ] using
    sum_le_sum (s := univ) (fun a _ => no_pass f (L f a) steps (bad a))

def twice (p : A → Bool) (x : A × A) : Bool := p x.1 || p x.2

theorem double_count (p : A → Bool) :
    count (twice p) + (count fun a => !p a)^2 = (Fintype.card A)^2 := by
  let S := univ.filter fun a => (!p a) = true
  have split : (univ.filter fun z : A × A => (!twice p z) = true) = S ×ˢ S := by
    ext z
    simp [S, twice]
  have c := count_complement (twice p)
  unfold count at c ⊢
  rw [split, card_product, Fintype.card_prod] at c
  simpa only [sq, S] using c

theorem yes_twice (p : A → Bool) (single : 5 * Fintype.card A ≤ 8 * count p) :
    55 * Fintype.card (A × A) ≤ 64 * count (twice p) := by
  have bound : 8 * (count fun a => !p a) ≤ 3 * Fintype.card A := by
    linarith only [count_complement p, single]
  rw [Fintype.card_prod]
  linarith only [Nat.pow_le_pow_left bound 2, double_count p]

theorem no_twice (p : A → Bool) (single : 16 * count p ≤ Fintype.card A) :
    8 * count (twice p) ≤ Fintype.card (A × A) := by
  have bound : 15 * Fintype.card A ≤ 16 * (count fun a => !p a) := by
    linarith only [count_complement p, single]
  rw [Fintype.card_prod]
  linarith only [Nat.pow_le_pow_left bound 2, double_count p, Nat.zero_le ((Fintype.card A)^2)]

theorem yes_average (p : B × A → Bool) (bad : Finset B)
    (small : 12*bad.card ≤ Fintype.card B)
    (ok : ∀ b ∉ bad, 55*Fintype.card A ≤ 64*count (fun a => p (b,a))) :
    3 * Fintype.card (B × A) ≤ 4 * count p := by
  classical
  let w := fun b => count (fun a => p (b,a))
  have h := sum_le_sum (s := badᶜ) (fun b hb => ok b (mem_compl.mp hb))
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, ← Finset.mul_sum] at h
  have sub := sum_le_sum_of_subset_of_nonneg (f := w) (subset_univ badᶜ)
    (fun _ _ _ => Nat.zero_le _)
  have sz := card_compl_add_card bad
  rw [Fintype.card_prod, count_prod]
  linarith only [h, sub, Nat.mul_le_mul_right (Fintype.card A) small,
    congrArg (fun x => x * Fintype.card A) sz, Nat.zero_le (Fintype.card B * Fintype.card A)]

theorem no_average (p : B × A → Bool) (bad : Finset B)
    (small : 12*bad.card ≤ Fintype.card B)
    (ok : ∀ b ∉ bad, 8*count (fun a => p (b,a)) ≤ Fintype.card A) :
    4 * count p ≤ Fintype.card (B × A) := by
  classical
  let w := fun b => count (fun a => p (b,a))
  have h := sum_le_sum (s := badᶜ) (fun b hb => ok b (mem_compl.mp hb))
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, ← Finset.mul_sum] at h
  have bnd : ∑ b ∈ bad, w b ≤ bad.card * Fintype.card A := by
    simpa using sum_le_card_nsmul bad w (Fintype.card A) (fun _ _ => count_cap _)
  have sz := card_compl_add_card bad
  rw [Fintype.card_prod, count_prod, ← sum_add_sum_compl bad]
  linarith only [h, bnd, Nat.mul_le_mul_right (Fintype.card A) small,
    congrArg (fun x => x * Fintype.card A) sz, Nat.zero_le (Fintype.card B * Fintype.card A)]

abbrev Pair (A : Type) (n t : ℕ) := Seed A n t × Seed A n t

/-- Reuse the constructed function, but give each invocation independent
coins and a fresh validation set. Either passing invocation suffices. -/
def accepts (L : Learner n A) (F : B → Input (Fin n) → Bool)
    (z : B × Pair A n t) : Bool :=
  twice (trial L (F z.1)) z.2

def Learns (L : Learner n A) : Prop :=
  ∀ f : Input (Fin n) → Bool,
    2 * (univ.filter fun x => f x = true).card = 2^n →
    (∃ H : Tree (Fin n), H.leaves ≤ n ∧ ∀ x, H.run x = f x) → accurate L f

def Capped (L : Learner n A) (r : ℕ) : Prop :=
  ∀ f a, (L f a).leaves ≤ n^r

theorem accept_yes (L : Learner n A) (F : B → Input (Fin n) → Bool)
    (steps : n = 16*t) (bad : Finset B) (small : 12 * bad.card ≤ Fintype.card B)
    (learn : ∀ b ∉ bad, accurate L (F b)) :
    3 * Fintype.card (B × Pair A n t) ≤ 4 * count (accepts (t := t) L F) := by
  apply yes_average _ bad small
  intro b hb
  exact yes_twice _ (yes_trial L (F b) steps (learn b hb))

theorem accept_no (L : Learner n A) (F : B → Input (Fin n) → Bool)
    (steps : n = 16*t) (bad : Finset B) (small : 12 * bad.card ≤ Fintype.card B)
    (onBad : ∀ b ∉ bad, ∀ a, 256 * 2^n < n * errors (F b) (L (F b) a)) :
    4 * count (accepts (t := t) L F) ≤ Fintype.card (B × Pair A n t) := by
  apply no_average _ bad small
  intro b hb
  exact no_twice _ (no_trial L (F b) steps (onBad b hb))

end UniformBarrier.Validation
