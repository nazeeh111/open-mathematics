import OctahedralExitPaths

/-! Transit from acz to bcz after any nonempty subset of the three candidate
replacements. Feasibility of the corresponding simultaneous geometric
replacements is separate from this face-adjacency calculation. -/
namespace OctahedralExitSubsets
open OctahedralExitPaths

section Exhaustion
variable {α : Type} [DecidableEq α] (edge : α → α → Bool) (finish : α → Bool)

def Route (a : α) : List α → Prop
  | [] => finish a = true
  | b::t => edge a b = true ∧ Route b t

def search : Nat → α → List α → Bool
  | 0,a,_ => finish a
  | k+1,a,s => s.any (fun b => edge a b && search k b (s.erase b))

theorem search_exact (k : Nat) (s : List α) (a : α) (hs : s.length = k) :
    search edge finish k a s = true ↔ ∃ t, t.Perm s ∧ Route edge finish a t := by
  induction k generalizing a s with
  | zero =>
    have he := List.length_eq_zero_iff.mp hs
    subst s
    constructor
    · intro h; exact ⟨[],.refl _,h⟩
    · rintro ⟨t,ht,hr⟩
      have : t = [] := List.length_eq_zero_iff.mp ht.length_eq
      simpa [this,Route,search] using hr
  | succ k ih =>
    simp only [search,List.any_eq_true,Bool.and_eq_true]
    constructor
    · rintro ⟨b,hb,hab,hrec⟩
      have hlen := (List.perm_cons_erase hb).length_eq
      obtain ⟨row,perm,hr⟩ := (ih _ _ (by simp at hlen; omega)).mp hrec
      exact ⟨b::row,List.cons_perm_iff_perm_erase.mpr ⟨hb,perm⟩,hab,hr⟩
    · rintro ⟨row,hrow,hr⟩
      cases row with
      | nil => have hlen := hrow.length_eq; simp at hlen; omega
      | cons b row =>
        obtain ⟨hb,perm⟩ := List.cons_perm_iff_perm_erase.mp hrow
        have hlen := hrow.length_eq
        have he := perm.length_eq
        exact ⟨b,hb,hr.1,(ih _ _ (by simp at hlen; omega)).mpr ⟨row,perm,hr.2⟩⟩

variable (entry : α → Bool)

def test (s : List α) := s.any (fun a =>
  entry a && search edge finish (s.erase a).length a (s.erase a))

def HasTransit (s : List α) : Prop := ∃ a t, (a::t).Perm s ∧ entry a = true ∧ Route edge finish a t

theorem test_exact (s : List α) : test edge finish entry s = true ↔ HasTransit edge finish entry s := by
  simp only [test,List.any_eq_true,Bool.and_eq_true,HasTransit]
  constructor
  · rintro ⟨a,ha,hin,rec⟩
    obtain ⟨t,ht,hr⟩ := (search_exact _ _ _ _ _ rfl).mp rec
    exact ⟨a,t,List.cons_perm_iff_perm_erase.mpr ⟨ha,ht⟩,hin,hr⟩
  · rintro ⟨a,t,ht,hin,hr⟩
    obtain ⟨ha,perm⟩ := List.cons_perm_iff_perm_erase.mp ht
    exact ⟨a,ha,hin,(search_exact _ _ _ _ _ rfl).mpr ⟨t,perm,hr⟩⟩
end Exhaustion

def replace (mesh : List Cell) (i : Nat) :=
  let s := seam i
  mesh.filter (fun f => f != (s ||| bit i) && f != (s ||| bit 9)) ++
    (corners s).map (fun j => ((s-bit j) ||| bit i) ||| bit 9)

def mesh (subset : Nat) := ((List.range 3).filter subset.testBit).foldl replace pull
def adjacent (a b : Cell) := (corners (a &&& b)).length == 3
def owner (f : Cell) (c : Cell) := (c &&& f) == f
def entry := owner (mask [0,2,8])
def finish := owner (mask [1,2,8])
def admits (subset : Nat) := HasTransit adjacent finish entry (mesh subset)
def subsets := [1,2,3,4,5,6,7]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem meshes : subsets.map (fun s => (mesh s).length) = [13,13,14,13,14,14,15] ∧
    subsets.all (fun s => (mesh s).eraseDups == mesh s &&
    (mesh s).all (fun c => (corners c).length == 4) &&
    ((mesh s).filter entry).length == 1 && ((mesh s).filter finish).length == 1) = true := by
  decide +kernel

/-- The viable subsets are ak, bk, ak+bk and ck. Neither double subset
containing ck nor the full triple has a spanning port path. -/
theorem classification (s : Nat) (hs : s ∈ subsets) :
    admits s ↔ s ∈ [1,2,3,4] := by
  unfold admits
  rw [← test_exact]
  simp only [subsets,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with h|h|h|h|h|h|h <;> subst s <;>
    decide +kernel

#print axioms search_exact
#print axioms meshes
#print axioms classification
end OctahedralExitSubsets
