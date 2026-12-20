import Span

/-!
Parts of the sparse-neighborhood argument. The finite checks work on
the ends of directed pieces. The counting hypotheses in the last
theorem are explicit inequalities on the actual path counts.
-/
namespace Adam.Sparse
open Finset
open OMA.S_opg_adams_conjecture OMA.AdamBridge Adam.Span
open scoped Classical

/-- Along a passage the number of usable two-tail exchanges is at least
the drop in the number of wins against the other cycle. The permutation
is the successor map of the other cycle. -/
theorem exchanges {α : Type*} [Fintype α] [DecidableEq α]
    (R : ℕ → Finset α) (π : Equiv.Perm α) (m : ℕ) :
    (R 0).card ≤ (R m).card +
      ∑ i ∈ range m, ((R i).image π.symm \ R (i+1)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    let A := (R m).image π.symm
    have eq : A.card = (R m).card := card_image_of_injective _ π.symm.injective
    have incl : A ⊆ R (m+1) ∪ (A \ R (m+1)) := by
      intro x h
      by_cases h' : x ∈ R (m+1)
      · exact mem_union_left _ h'
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h,h'⟩)
    have le := le_trans (card_le_card incl) (card_union_le _ _)
    rw [sum_range_succ]
    dsimp [A] at eq le
    omega

/-- The gain tested in the preceding bound uses opposite directions
on the two crossed links. -/
theorem exchange_test {α : Type*} [DecidableEq α]
    (A B : Finset α) (π : Equiv.Perm α) (u : α) :
    u ∈ A.image π.symm \ B ↔ π u ∈ A ∧ u ∉ B := by
  simp [Equiv.symm_apply_eq]

/- A,B,C,D have the codes 1,2,3,4. On the tail side 0,5 denote y,p
and on the head side they denote s,x. A cut label represents two ends,
with the tail on the piece before the cut and the head on the piece
after the cut. Each virtual label represents a singleton piece. -/
namespace Cuts

abbrev Links := List (ℕ × ℕ)

structure Case where
  actual : List ℕ
  virtual : List ℕ
  cross : Links
  links : Links

def casesTable : List Case :=
  [⟨[1,2],[],[],[(0,2),(1,5),(2,0),(5,1)]⟩,
   ⟨[],[1,2],[],[(0,2),(1,5),(2,0),(5,1)]⟩,
   ⟨[3],[4],[],[(0,3),(4,0),(3,5),(5,4)]⟩,
   ⟨[2],[3,4],[(2,3)],[(0,2),(3,5),(4,0),(2,3),(5,4)]⟩,
   ⟨[4,2],[1],[(4,1)],[(0,2),(1,5),(4,1),(2,0),(5,4)]⟩,
   ⟨[2,4],[1],[(2,4)],[(0,2),(1,5),(2,4),(4,0),(5,1)]⟩,
   ⟨[2,4,1],[],[(2,1)],[(0,2),(2,1),(4,0),(1,5),(5,4)]⟩,
   ⟨[3,4,2],[],[(4,2)],[(0,3),(3,5),(4,2),(2,0),(5,4)]⟩,
   ⟨[4,3,2],[],[(4,2)],[(0,3),(3,5),(4,2),(2,0),(5,4)]⟩,
   ⟨[4,2,3],[],[(4,2)],[(0,3),(3,5),(4,2),(2,0),(5,4)]⟩,
   ⟨[4,2],[3],[(4,3)],[(0,2),(3,5),(4,3),(2,0),(5,4)]⟩]

def fetch : Links → ℕ → ℕ
  | [], _ => 99
  | (a,b)::es, t => if t = a then b else fetch es t

def allowed : Links :=
  [(5,1),(1,5),(0,2),(2,0),(0,3),(3,5),(5,4),(4,0)]

/-- For each head, follow its unchanged piece to the next tail.
The entry 5 ↦ 0 is the new arc x → y. -/
def pieces (z : Case) : Links :=
  [(5,0)] ++ (0 :: z.actual).zip (z.actual ++ [5]) ++ z.virtual.zip z.virtual

def orbit (p : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | x, n+1 => x :: orbit p (p x) n

def valid (z : Case) : Bool :=
  let tails := 0 :: 5 :: (z.actual ++ z.virtual)
  let f := fun t => fetch (pieces z) (fetch z.links t)
  let seen := orbit f 0 tails.length
  decide (tails.Nodup ∧ (z.links.map Prod.fst).Nodup ∧
    (z.links.map Prod.snd).Nodup ∧ seen.Nodup) &&
  tails.all (fun i => seen.contains i && (z.links.map Prod.fst).contains i &&
    (z.links.map Prod.snd).contains i) &&
  z.links.all (fun e => (allowed ++ z.cross).contains e) &&
  (f (seen.getLastD 99) == 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem all_eleven : casesTable.length = 11 ∧ casesTable.all valid = true := by
  decide

/-- Path positions in the all-actual A,B,D case. The disjunctions
select AB, D before B, A before D (the converse), or BDA, respectively.
The variables are times along the path, indexed by the seven bands. -/
theorem choose (a₁ b₂ d₄ a₆ b₇ : ℕ)
    (h₁ : b₇ ≠ a₁) (h₂ : d₄ ≠ b₂) (h₃ : d₄ ≠ a₆) :
    (a₁ < b₂ ∨ a₁ < b₇ ∨ a₆ < b₂ ∨ a₆ < b₇) ∨
      d₄ < b₂ ∨ a₆ < d₄ ∨
      (b₂ < d₄ ∧ d₄ < a₁) ∨ (b₇ < d₄ ∧ d₄ < a₆) := by
  omega

end Cuts

theorem iterate_ratio (D K : ℕ) (M : ℕ → ℕ) (s : ℕ)
    (step : ∀ j < s, D * M j ≤ K * M (j+1)) :
    D^s * M 0 ≤ K^s * M s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h := ih (fun j hj => step j (Nat.lt_succ_of_lt hj))
    calc
      D^(s+1) * M 0 = D * (D^s * M 0) := by ring
      _ ≤ D * (K^s * M s) := Nat.mul_le_mul_left _ h
      _ = K^s * (D * M s) := by ring
      _ ≤ K^s * (K * M (s+1)) := Nat.mul_le_mul_left _ (step s (by omega))
      _ = K^(s+1) * M (s+1) := by ring

/-- Arbitrary depth and ratios, with denominators cleared. The two
finite path inequalities are the estimates to prove for marks chosen
from the tournament. Neither is asserted universally here. -/
theorem descent {n : ℕ} (T : Fin n → Fin n → Prop)
    (hirr : ∀ i, ¬ T i i) (ht : ∀ i j, i ≠ j → (T i j ↔ ¬ T j i))
    (D K L s : ℕ) (F : ℕ → Finset (Fin n × Fin n))
    (strict : K^s * L < D^s)
    (S : Finset (Fin n × Fin n)) (initial : (F 0).Nonempty)
    (inside : ∀ j ≤ s, F j ⊆ S) (arcs : ∀ e ∈ S, T e.1 e.2)
    (maps : ∀ j < s, 4 * D * augmented T (F j) ≤
      D * mass T (F j) + K * mass T (F (j+1)))
    (recover : mass T (F s) ≤ L * mass T (F 0)) :
    ∃ e ∈ S, (cycles (reverse T e.1 e.2)).ncard < (cycles T).ncard := by
  obtain ⟨e,he⟩ := initial
  have hm : 0 < mass T (F 0) := by
    have hx := one_le_pathCount T hirr e.1 e.2 (arcs e (inside 0 (Nat.zero_le s) he))
    have hy := single_le_sum (f := fun f : Fin n × Fin n =>
        pathCount T f.1 f.2 + pathCount T f.2 f.1)
      (s := F 0) (fun _ _ => Nat.zero_le _) he
    unfold mass
    exact lt_of_lt_of_le (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)) hy
  by_contra! bad
  have step (j : ℕ) (hj : j < s) : D * mass T (F j) ≤ K * mass T (F (j+1)) := by
    have small : mass T (F j) ≤ 2 * augmented T (F j) := by
      unfold mass augmented
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro u hu
      have hs := inside j hj.le hu
      have no := not_lt.mpr (bad u hs)
      have large := mt (decrease_of_paths T hirr ht u.1 u.2 (arcs u hs)) no
      omega
    have lower := Nat.mul_le_mul_left (2 * D) small
    nlinarith only [lower, maps j hj]
  have h := iterate_ratio D K (fun j => mass T (F j)) s step
  have impossible : D^s * mass T (F 0) < D^s * mass T (F 0) := by
    calc
      _ ≤ K^s * mass T (F s) := h
      _ ≤ K^s * (L * mass T (F 0)) := Nat.mul_le_mul_left _ recover
      _ = (K^s * L) * mass T (F 0) := by ring
      _ < D^s * mass T (F 0) := Nat.mul_lt_mul_of_pos_right strict hm
  exact (Nat.lt_irrefl _ impossible)

end Adam.Sparse
