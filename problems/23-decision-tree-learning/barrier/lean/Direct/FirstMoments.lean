import Direct.FirstTag

/-! At each exponent keep only tail monomials, except for the first block.
All other moment equations follow from the retained equations. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.First
set_option maxHeartbeats 1100000

variable {n b h d m : ℕ} {U : Type} [Fintype U]
open Polynomial

/-- A moment at exponent h, restricted to points with ones on P. -/
def mom (x : U → Point n) (w : U → R) (h : ℕ) (P : Point n) : R :=
  ∑ u, if P ⊆ x u then w u * tag (x u) ^ h else 0

/-- Inserting a bit in the restriction realizes multiplication by the
corresponding Boolean coordinate, also if that bit was already present. -/
theorem lift_eq (x : U → Point n) (w : U → R) (P : Point n) (a j : ℕ) :
    mom x w (a + 2^j) P =
      ∑ i : Fin n, ((X : R) ^ (2 ^ j)) ^ i.val * mom x w a (insert i P) := by
  unfold mom
  simp_rw [mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin n)))]
  apply sum_congr rfl
  intro u _
  rw [pow_add, fresh]
  by_cases hp : P ⊆ x u
  · rw [if_pos hp, ← mul_assoc, mul_sum]
    calc
      _ = ∑ i ∈ x u, ((X : R) ^ (2 ^ j)) ^ i.val *
        (if insert i P ⊆ x u then w u * tag (x u) ^ a else 0) := by
        apply sum_congr rfl
        intro i hi
        rw [if_pos (insert_subset_iff.mpr ⟨hi,hp⟩),mul_comm]
      _ = _ := by
        apply sum_subset (subset_univ _)
        intro i _ hi
        simp [insert_subset_iff,hi]
  · simp [hp, insert_subset_iff]

/-- When the tail coefficients vanish, the first b vanish by a
Vandermonde system. Coordinates on the tail may include repetitions. -/
theorem recover_head (hb : b ≤ n) (v : Fin n → R)
    (tail : ∀ i : Fin n, b ≤ i.val → v i = 0)
    (equations : ∀ j : Fin b, (∑ i : Fin n, ((X : R) ^ (2 ^ j.val)) ^ i.val * v i) = 0)
    (i : Fin n) (small : i.val < b) : v i = 0 := by
  let e : Fin b → Fin n := fun j => ⟨j.val,j.isLt.trans_le hb⟩
  have z : (fun t : Fin b => v (e t)) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero powers_injective
    intro j
    rw [← equations j]
    let f : Fin n → R := fun k => ((X : R) ^ (2^j.val)) ^ k.val * v k
    calc
      _ = ∑ k ∈ univ.filter (fun k : Fin n => k.val < b), f k := by
        refine sum_bij (fun t _ => e t) ?_ ?_ ?_ (by intros; rfl)
        · intro t _
          exact mem_filter.mpr ⟨mem_univ _,t.isLt⟩
        · intro a _ c _ he
          exact Fin.ext (congrArg (fun k : Fin n => k.val) he)
        · intro a ha
          exact ⟨⟨a.val,(mem_filter.mp ha).2⟩, mem_univ _,rfl⟩
      _ = _ := by
        apply sum_subset (filter_subset _ _)
        intro k hk hnot
        have hk' : b ≤ k.val := le_of_not_gt (fun hl => hnot (mem_filter.mpr ⟨hk,hl⟩))
        simp [f,tail k hk']
  exact congrFun z ⟨i.val,small⟩

/-- Numerical column supports retained at each exponent. -/
def tailBits (n b : ℕ) : Point n := univ.filter (fun i => b ≤ i.val)

def slots (n d h : ℕ) : Finset (Point n) :=
  if h = 0 then univ.filter (fun P : Point n => P.card ≤ d)
  else powersetCard d (tailBits n (bits h))

variable {x : U → Point n} {w : U → R}

/-- The degree below d can be read from a smaller exponent. -/
theorem raise_from_lower (h0 : 0 < h) (P : Point n) (hp : P.card < d)
    (earlier : ∀ a < h, ∀ Q : Point n, Q.card ≤ d → mom x w a Q = 0) :
    mom x w h P = 0 := by
  have lo := (bits_bounds h0).1
  let r := bits h - 1
  have sub : h - 2^r < h := Nat.sub_lt h0 (by positivity)
  conv_lhs => arg 3; rw [← Nat.sub_add_cancel (show 2^r ≤ h from lo)]
  rw [lift_eq]
  apply sum_eq_zero
  intro i _
  rw [earlier _ sub _ (by have := card_insert_le i P; omega), mul_zero]

/-- To settle a product with one small coordinate, it suffices to know
the equations at earlier exponents and the products using any tail bit. -/
theorem head_step (h0 : 0 < h) (hn : h < 2^n)
    (P : Point n) (hp : P.card < d)
    (earlier : ∀ a < h, ∀ Q : Point n, Q.card ≤ d → mom x w a Q = 0)
    (tail : ∀ i : Fin n, bits h ≤ i.val → mom x w h (insert i P) = 0)
    (i : Fin n) (small : i.val < bits h) : mom x w h (insert i P) = 0 := by
  apply recover_head (fits h0 hn) (fun k => mom x w h (insert k P)) tail _ i small
  intro j
  rw [← lift_eq]
  obtain ⟨a,r,ah,eq⟩ := carry h0 j.isLt
  rw [eq, lift_eq]
  apply sum_eq_zero
  intro k _
  rw [earlier _ ah _ (by have := card_insert_le k P; omega), mul_zero]

theorem same_exponent (h0 : 0 < h) (hn : h < 2^n)
    (earlier : ∀ a < h, ∀ Q : Point n, Q.card ≤ d → mom x w a Q = 0)
    (here : ∀ Q ∈ slots n d h, mom x w h Q = 0)
    (P : Point n) (hp : P.card ≤ d) : mom x w h P = 0 := by
  let small : Point n := univ.filter (fun i => i.val < bits h)
  suffices aux : ∀ k : ℕ, ∀ Q : Point n, Q.card ≤ d →
      (Q ∩ small).card ≤ k → mom x w h Q = 0 from aux _ P hp le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro Q hQ le
    rcases hQ.eq_or_lt with eq|lt
    · by_cases all : Q ⊆ tailBits n (bits h)
      · apply here
        rw [slots,if_neg h0.ne']
        exact mem_powersetCard.mpr ⟨all, eq⟩
      obtain ⟨i,hi,notTail⟩ := not_subset.mp all
      have ilt : i.val < bits h := by simpa [tailBits] using notTail
      have ins : insert i (Q.erase i) = Q := insert_erase hi
      have less : (Q.erase i).card < d := by
        rw [← eq]
        exact card_erase_lt_of_mem hi
      rw [← ins]
      apply head_step h0 hn _ less earlier _ i ilt
      intro j big
      have s : (insert j (Q.erase i) ∩ small) ⊂ Q ∩ small := by
        constructor
        · intro t ht
          obtain ⟨ht,hs⟩ := mem_inter.mp ht
          rcases mem_insert.mp ht with rfl | ht
          · have : t.val < bits h := (mem_filter.mp hs).2
            omega
          exact mem_inter.mpr ⟨(mem_erase.mp ht).2,hs⟩
        · intro sub
          have key := mem_inter.mp (sub (mem_inter.mpr ⟨hi,
            show i ∈ small from mem_filter.mpr ⟨mem_univ _,ilt⟩⟩))
          rcases mem_insert.mp key.1 with equal|stays
          · subst j
            omega
          exact (mem_erase.mp stays).1 rfl
      exact ih _ (lt_of_lt_of_le (card_lt_card s) le) _ ((card_insert_le j _).trans less) le_rfl
    · exact raise_from_lower h0 Q lt earlier

theorem all_moments (bound : m ≤ 2^n)
    (seen : ∀ a < m, ∀ Q ∈ slots n d a, mom x w a Q = 0) :
    ∀ h < m, ∀ P : Point n, P.card ≤ d → mom x w h P = 0 := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht P hp
    by_cases base : t = 0
    · exact seen t ht P (by simp [slots,base,hp])
    exact same_exponent (Nat.pos_of_ne_zero base) (lt_of_lt_of_le ht bound)
      (fun a ha => ih a ha (lt_trans ha ht)) (seen t ht) P hp

end Direct.First
