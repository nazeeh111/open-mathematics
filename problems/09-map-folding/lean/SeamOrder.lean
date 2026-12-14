import StaticEquivalence
import FrameBoundary
import Construct
import Projection

/-!
The information common to both seams. Every valid physical order is
read out at an interior guard. Within a column all three row orders are
fixed by the same strip permutation. The proofs use ordinary row-column
coordinates even on reflected passes.
-/
namespace ThreeRows.Seams
open Lift Frames Transmission Columns
open MapFolding (ValidStack)

variable {f : Program} {o : Face f → Face f → Prop} {w : Stack}
    {r : Rank} {i j s : Nat}

theorem width_guard (f : Program) (i : Nat) (hs : s ≤ f.K) :
    widthAt f (spot f s) i = 7 := by
  have a := guardAt (f := f) (s := s) i (by omega)
  rw [widthAt,a.1]
  cases oddAt s <;> rfl

def guardCell (f : Program) (s : Nat) (hs : s ≤ f.K) (u : Fin 3) (c : Fin 7)
    (i : Fin f.p) : Face f :=
  (u,⟨full f i.val (spot f s) c.val,
    full_lt i.isLt (spot_bound (by omega)) (by rw [width_guard f _ hs]; exact c.isLt)⟩)

/-- The guard position has aligned starting parity s mod 2.
The bit specifying reversal is row + local column + starting parity. -/
def Carries (f : Program) (o : Face f → Face f → Prop) (p : Rank) :=
  ∀ s, 1 ≤ s → ∀ hs : s ≤ f.K, ∀ (u : Fin 3) (c : Fin 7) (i j : Fin f.p),
    o (guardCell f s hs u c i) (guardCell f s hs u c j) ↔
      if (s+u.val+c.val)%2 = 0 then p i.val < p j.val else p j.val < p i.val

def norm (s : Nat) (u : Fin 3) (c : Fin 7) :=
  (if oddAt s then 2-u.val else u.val)*7+c.val

theorem probe (hs : s ≤ f.K) (u : Fin 3) (c : Fin 7) (i : Fin f.p) (w : Stack) :
    w (atFace f (guardCell f s hs u c i)) = reading f w s i.val (norm s u c) := by
  have a := guardAt (f := f) (s := s) i.val (by omega)
  have hc : c.val < widthAt f (spot f s) i.val := by
    rw [width_guard _ _ hs]; exact c.isLt
  simp only [atFace,guardCell,local_full i.isLt (spot_bound (s := s) (f := f) (by omega)) hc,
    site,width_guard _ _ hs,reading,sensor,a.2,norm]
  cases oddAt s
  · rfl
  · change w _ = w ⟨_,_,reflectCell ((2-u.val)*7+c.val)⟩
    rw [show reflectCell ((2-u.val)*7+c.val) = u.val*7+c.val by unfold reflectCell; omega]

private theorem pair_part {l : List Nat} {g : Nat → Word} {k}
    (h : Up (l.flatMap g)) (m : k ∈ l) : Up (g k) := by
  induction l with
  | nil => simp at m
  | cons a l ih =>
    rw [List.flatMap_cons] at h
    obtain ⟨u,v,_⟩ := List.pairwise_append.mp h
    rcases List.mem_cons.mp m with eq|inside
    · exact eq.symm ▸ u
    · exact ih v inside

theorem weave_at {u v : Rank} {k} (h : Up (weave u v)) (hk : k < 21) :
    if k%2 = 0 then u k < v k else v k < u k := by
  have member : ∀ k < 21, k ∈ guardWord := by decide +kernel
  unfold weave at h
  have pair := pair_part h (member k hk)
  by_cases p : k%2 = 0 <;> simp [p,Up] at pair ⊢ <;> exact pair

theorem same_copies {a : Readings} (h : Atlas f a) (hi : i < f.p) (hj : j < f.p)
    (lt : read a i < read a j) (lo : 1 ≤ s) (hs : s ≤ f.K)
    (u : Fin 3) (c : Fin 7) :
    let b := norm s u c
    if (s+u.val+c.val)%2 = 0 then a s i b < a s j b else a s j b < a s i b := by
  have bound : norm s u c < 21 := by unfold norm; split <;> omega
  have par : norm s u c % 2 = (u.val+c.val)%2 := by unfold norm; split <;> omega
  have r := h.everywhere all_moves hi hj lt lo hs
  unfold registered record at r
  dsimp only
  split at r <;> have q := weave_at r bound <;> split at q <;> split <;> first | exact q | omega

theorem carries (shown : Shows f o w) (a : Atlas f (reading f w)) :
    Carries f o (read (reading f w)) := by
  intro s lo hs u c i j
  rw [shown,probe hs u c i w,probe hs u c j w]
  by_cases d : i.val = j.val
  · simp [d]
  have ne := a.distinct all_moves i.isLt j.isLt d
  rcases Nat.lt_or_gt_of_ne ne with h|h
  · have order := same_copies a i.isLt j.isLt h lo hs u c
    dsimp only at order
    split at order <;> split <;> omega
  · have order := same_copies a j.isLt i.isLt h lo hs u c
    dsimp only at order
    split at order <;> split <;> omega

end ThreeRows.Seams
