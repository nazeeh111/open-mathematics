import RowBatches
import PathCount

/-!
The length in (7) and (13) is determined by the retained table, the
number of pools and the height. This file also constructs all batches
used in the length argument. The input still includes the local
comparison rules and the separate counting proof for the assignments.
-/
namespace C7.ExactLength
open C7.Batch C7.Ledger C7.Depth Seven Seven.Template C7.Across
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 30000

def twice (t : List Batch.Row) :=
  (t.map (fun u => if u.tags.length = 2 then u.freq else 0)).sum

def offers (t : List Batch.Row) :=
  (t.map (fun u => u.tags.length * u.freq)).sum

def short (t : List Batch.Row) := t.all (fun u => decide (u.tags.length ≤ 2))

theorem bounds {t : List Batch.Row} (h : short t = true) :
    twice t ≤ (amounts t).sum ∧ offers t ≤ 2*(amounts t).sum := by
  induction t with
  | nil => simp [twice,offers,amounts]
  | cons u t ih =>
    have all := List.all_eq_true.mp h
    have two : u.tags.length ≤ 2 := of_decide_eq_true (all _ (List.mem_cons_self ..))
    have rest : short t = true :=
      List.all_eq_true.mpr (fun y hy => all y (List.mem_cons_of_mem u hy))
    have ⟨e,b⟩ := ih rest
    have v := Nat.mul_le_mul_right u.freq two
    simp only [twice,offers,amounts,List.map_cons,List.sum_cons] at e b ⊢
    split <;> omega

def span (t : List Batch.Row) (Z q r : Nat) :=
  Heights.units Z (twice t) q (offers t) r

def length (t : List Batch.Row) (Z q r : Nat) := 5*(10^40 * span t Z q r)

theorem positive {Z : Nat} (hz : 0 < Z) (t : List Batch.Row) (q r : Nat) :
    0 < length t Z q r :=
  Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Heights.positive hz _ _ _ _))

def levels (t : List Batch.Row) (Z q r : Nat) :=
  Heights.layers Z (twice t) q Heights.F r

def bill (t s : List Batch.Row) (Z J : Nat) (ps : List Bucket) (r : Nat) :=
  PathCount.costs (Heights.main Z Heights.F r)
    (Depth.sum Level.first (levels t Z ps.length r))
    (Depth.sum Level.reserve (levels t Z ps.length r)) ++
  PathCount.book Z Marked.base J ps (RowBatches.groups s Heights.F r)

variable {Ω A N C R L I O : Type}

/-- A compressed ledger, its actual refinement and the corresponding
    scheduled assignments give a code at the prescribed length. Here
    r is the distance of the first nonroot level from the leaves. -/
theorem code {Z J r c : Nat} {t s : List Batch.Row} {ps : List Bucket}
    (table : Checked Z Marked.base J t ps)
    (zpos : 0 < Z) (jpos : 0 < J) (bits : Z ≤ 2^30000)
    (ok : fundedPrices ps = true) (pools : ps.length ≤ 63)
    (tags : short t = true) (refinement : s.map compress = t)
    (classes_ok : s.length + classes s ≤ 10^30) (height : r+1 = 10^24)
    (rate : Marked.base ≤ c) (small : c ≤ 4*Marked.base)
    (plans : List Ω) (w : Ω → Nat)
    (tree : Ω → Delay.Tree A N C R L I O)
    (members : Ω → List A) (encode : Ω → A → Seven.Template.Row)
    (unique : ∀ i ∈ plans, (members i).Nodup)
    (size : ∀ i ∈ plans, ∀ x ∈ members i,
      (encode i x).length = span t Z ps.length r)
    (scheduled : ∀ i ∈ plans, (tree i).Schedule)
    (localRules : ∀ i ∈ plans, (tree i).Local (fun x y => apart (encode i x) (encode i y)))
    (fixed : ∀ i ∈ plans, ∀ x y,
      (tree i).input x (tree i).root = (tree i).input y (tree i).root)
    (complete : ∀ i ∈ plans, ∀ x y,
      (tree i).output x (tree i).root = (tree i).output y (tree i).root → x = y)
    (total : 0 < (plans.map w).sum)
    (paths : PathCount.accounted c Marked.base (bill t s Z J ps r)
      (span t Z ps.length r) plans w members encode) :
    Code (Marked.smallest c (length t Z ps.length r)) (length t Z ps.length r) := by
  have ⟨e,b⟩ := bounds tags
  rw [table.total] at e b
  have f : 0 < Heights.F := by decide
  have batches := RowBatches.range refinement classes_ok Z Heights.F r f
  have ⟨inside_eq,outside_eq⟩ := RowBatches.totals Z s Heights.F r
  have rh : r = 10^24-1 := by omega
  have depth : (levels t Z ps.length r).length = 10^24-1 :=
    Eq.trans (Heights.length ..) rh
  have paid := Heights.fit e pools Heights.F r
  have root := Heights.root b pools (twice t) r
  have extent := Nat.le_of_eq (Heights.extent Z (twice t) ps.length (offers t) r)
  have interior := Eq.trans inside_eq
    (congrArg (fun n => n * Heights.main Z Heights.F r) rh)
  exact from_levels (m := 10^40) (d := span t Z ps.length r)
    (T := Heights.F^(r+1)) (top := Heights.upper Z (twice t) ps.length (offers t) r)
    table jpos ok (fun a h => (batches a h).1) interior (Nat.le_of_eq outside_eq)
    bits zpos height rfl (Heights.size_eq Z r) (fun a h => (batches a h).2)
    (levels t Z ps.length r) paid depth root extent
    plans w tree members encode unique size scheduled localRules fixed complete
    (Nat.le_refl _) rate small total (PathCount.raw paths)

#print axioms C7.ExactLength.bounds
#print axioms C7.ExactLength.positive
#print axioms C7.ExactLength.code
end C7.ExactLength
