import Direct.WeakFlat
import Direct.WeakPacking

/-! Independent finite statements for projection, averaging, and packing.
The coordinate convention in this consumer uses ordinary ZMod 2 vectors. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CheckWeak
set_option maxHeartbeats 1900000

abbrev K := ZMod 2
abbrev Pairs (t : ℕ) := Fin t → K × K

def inner {t : ℕ} (x : Pairs t) : K := ∑ i, (x i).1 * (x i).2

def chi (v : K) : ℤ := if v = 0 then 1 else -1

variable {n m s : ℕ}

theorem accepted (f : Fin m → (Fin n → K) →ₗ[K] Pairs (2*s)) :
    ∃ M : Finset (Fin m),
      s*M.card ≤ finrank K (Pairs (2*s)) * (univ : Finset (Fin m)).card -
        finrank K (LinearMap.range
          (LinearMap.pi (fun i : (univ : Finset (Fin m)) => f i))) ∧
      ∀ S : Finset (Fin m), Disjoint M S → S.Nonempty →
      let T := LinearMap.ker (LinearMap.pi (fun i : M => f i))
      ∀ (label : T →ₗ[K] K) (offset : S → Pairs (2*s)) (d : K),
        |∑ x : T, chi ((∑ i : S, inner (offset i + f i x)) + (d + label x))| *
          (2:ℤ)^(s*S.card) ≤ Fintype.card T := by
  exact Direct.Weak.simultaneous f

theorem raw_cell {t : ℕ} (E : List (Direct.Weak.Aff t)) (a : Direct.Weak.Aff t) :
    |∑ x : Pairs t, if ∀ e ∈ E, Direct.Weak.eval e x = 0
      then chi (inner x + Direct.Weak.eval a x) else 0| ≤ (2:ℤ)^t := by
  have eq : (∑ x : Pairs t, if ∀ e ∈ E, Direct.Weak.eval e x = 0
      then chi (inner x + Direct.Weak.eval a x) else 0) = Direct.Weak.count E a := by
    unfold Direct.Weak.count
    refine sum_congr rfl ?_
    intro x _
    by_cases ok : ∀ e ∈ E, Direct.Weak.eval e x = 0
    · rw [if_pos ok,if_pos (show Direct.Weak.passed E x from ok)]
      rfl
    rw [if_neg ok,if_neg (show ¬ Direct.Weak.passed E x from ok)]
  rw [eq]
  exact Direct.Weak.restricted E a

variable {J X : Type} [Fintype J] [Fintype X]
  {B I : J → Type} [∀ j, Fintype (B j)] [∀ j, Fintype (I j)]

def matched (w u : ∀ j, B j) := univ.filter fun i => u i = w i

theorem contraction (w : ∀ j, B j) (d : J → ℕ) (W : ℕ)
    (sizes : ∀ j, Fintype.card (B j) = 2^(d j))
    (width : ∀ j, d j + Fintype.card (I j) ≤ W)
    (hit : ∀ u : ∀ j, B j, ∀ j : matched w u, X → I j → Bool)
    (F : (∀ j, B j) → X → ℚ) (Z r : ℚ) (hn : 0 ≤ Z) (hr : 0 ≤ r)
    (small : ∀ j, (1+r)^Fintype.card (I j) ≤ 3/2)
    (slots : ∀ u, ∀ S : ∀ j : matched w u, Finset (I j),
      |∑ x, ∏ j, ∏ k ∈ S j, (if hit u j x k then (1:ℚ) else -1)| ≤
        (Fintype.card X : ℚ) * r^(∑ j, (S j).card))
    (tags : ∀ u x, |F u x| ≤ Z *
        ∏ j, (if ∀ i, hit u j x i = true then 1/2 else 1)) :
    |∑ u, ∑ x, F u x| ≤ Z * Fintype.card X * Fintype.card (∀ j, B j) *
      (1-1/(4*2^W))^Fintype.card J := by
  refine Direct.Weak.joint_contraction (I := I) w hit F hn hr small ?_ slots tags
  intro j
  rw [sizes j,Nat.cast_pow,Nat.cast_ofNat]
  exact Direct.Weak.width_cost (width j)

theorem error_sign (f g : X → Bool) (v : ℚ)
    (h : (((univ : Finset X).filter (fun x => f x ≠ g x)).card : ℚ)
      ≤ Fintype.card X * (1/2 - v)) :
    Fintype.card X * (2 * v) ≤ ∑ x, (if f x = g x then (1:ℚ) else -1) :=
  Direct.Weak.advantage f g v h

theorem packing {A U : Type} (S : Finset U) (D : U → Finset A) (L d : ℕ)
    (h : ∀ j ∈ S, (S.filter fun i => ¬ Disjoint (D j) (D i)).card ≤ d)
    (hne : ∀ j ∈ S, (D j).Nonempty) (big : L*d < S.card) :
    ∃ P ⊆ S, L ≤ P.card ∧ (P : Set U).PairwiseDisjoint D :=
  (Direct.Weak.pack_domains S D L d h hne).resolve_left (not_le.mpr big)

#print axioms accepted
#print axioms raw_cell
#print axioms contraction
#print axioms error_sign
#print axioms packing
#print axioms Direct.Weak.loss_le
#print axioms Direct.Weak.chain_loss
#print axioms Direct.Weak.flat_projection
#print axioms Direct.Weak.simultaneous
#print axioms Direct.Weak.joint_contraction
#print axioms Direct.Weak.good_mass
#print axioms Direct.Weak.report_budget
#print axioms Direct.Weak.survives
end CheckWeak
