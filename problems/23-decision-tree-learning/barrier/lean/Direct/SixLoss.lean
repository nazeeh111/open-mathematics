import Direct.SixPrice

/-!
# A price of ten per mistake at the outer rule

All counts in this file are integers summed over inputs. A prediction
tree may stop anywhere. At a leaf the minority count charges the best
possible constant prediction, allowing intentional errors.
-/

open Finset
namespace Direct.Six
set_option maxHeartbeats 900000

def yesCount (A B : Word) : ℕ :=
  ((points A B).filter (fun x => gate x = true)).card

def size (A B : Word) : ℕ := (points A B).card

def guessing (n y : ℕ) := 10 * min y (n-y)

def Tree.fresh : Tree → Word → Word → Bool
  | .leaf, _, _ => true
  | .ask i t u, A, B => decide (i ∈ B ∧ i ∉ A) &&
      t.fresh A (B.erase i) && u.fresh (insert i A) B

def Tree.penalty : Tree → Word → Word → ℕ
  | .leaf, A, B => guessing (size A B) (yesCount A B)
  | .ask i t u, A, B => size A B + t.penalty A (B.erase i) + u.penalty (insert i A) B

theorem smaller (A B : Word) : yesCount A B ≤ size A B :=
  card_filter_le _ _

theorem counts (A B : Word) (i : Bit) :
    yesCount A (B.erase i) + yesCount (insert i A) B = yesCount A B := by
  have d := (divided (A:=A) (B:=B) i).1
  have h : Disjoint ((points A (B.erase i)).filter (fun x => gate x = true))
      ((points (insert i A) B).filter (fun x => gate x = true)) :=
    Disjoint.mono (filter_subset _ _) (filter_subset _ _) d
  unfold yesCount
  rw [← card_union_of_disjoint h,← filter_union,(divided i).2]

theorem size_eq (A B : Word) (valid : A ⊆ B) :
    size A B = 2^(B.card-A.card) := by
  suffices ∀ d : ℕ, ∀ X Y : Word, X ⊆ Y → Y.card = X.card+d → size X Y = 2^d from
    this _ A B valid (by have := card_le_card valid; omega)
  intro d
  induction d with
  | zero =>
    intro X Y sub c
    have xy := eq_of_subset_of_card_le sub (show Y.card ≤ X.card by omega)
    subst Y
    have h : points X X = {X} := by
      ext u
      rw [member,mem_singleton]
      exact ⟨fun h => Subset.antisymm h.2 h.1,fun eq => eq ▸ ⟨Subset.rfl,Subset.rfl⟩⟩
    simp [size,h]
  | succ d ih =>
    intro X Y sub c
    have ne : X ≠ Y := by rintro rfl;omega
    obtain ⟨i,hi,hx⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
    have lo := subset_erase.mpr ⟨sub,hx⟩
    have up := insert_subset hi sub
    have u := card_insert_of_not_mem hx
    have v := card_erase_of_mem hi
    have h : size X Y = size X (Y.erase i) + size (insert i X) Y := by
      unfold size
      rw [← card_union_of_disjoint (divided i).1,(divided i).2]
    rw [h,ih X (Y.erase i) lo (by omega),ih (insert i X) Y up (by omega),pow_succ]
    omega

/-- Bounds on the best penalty for a face containing n inputs of which
y are positive. At 16 inputs the value for y=3 or 13 is used on equal
initial answers. The mixed case is treated separately. -/
def low (n y : ℕ) : ℕ :=
  let q := min y (n-y)
  if q = 0 then 0 else
  match n with
    | 2 => 2
    | 4 => if q = 1 then 6 else 4
    | 8 => if q = 1 then 10 else if q = 2 then 12 else if q = 3 then 14 else 8
    | 16 => if q = 3 then 30 else 0
    | _ => 0

theorem low_stop (d y : ℕ) (h : d ≤ 4) (le : y ≤ 2^d) :
    low (2^d) y ≤ guessing (2^d) y := by
  have c : ∀ a : Fin 5, ∀ b : Fin 17, b.val ≤ 2^a.val →
       low (2^a.val) b.val ≤ guessing (2^a.val) b.val := by decide +kernel
  have bound : y ≤ 16 := le.trans (Nat.pow_le_pow_right (by decide) h)
  exact c ⟨d,by omega⟩ ⟨y,by omega⟩ le

theorem low_pay (d x y : ℕ) (h : d < 4) (hx : x ≤ 2^d) (hy : y ≤ 2^d) :
    low (2^(d+1)) (x+y) ≤ 2^(d+1) + low (2^d) x + low (2^d) y := by
  have c : ∀ a : Fin 4, ∀ u v : Fin 9, u.val ≤ 2^a.val → v.val ≤ 2^a.val →
       low (2^(a.val+1)) (u.val+v.val) ≤
       2^(a.val+1) + low (2^a.val) u.val + low (2^a.val) v.val := by decide +kernel
  have bound : 2^d ≤ 8 := Nat.pow_le_pow_right (n:=2) (by decide) (show d ≤ 3 by omega)
  exact c ⟨d,h⟩ ⟨x,by omega⟩ ⟨y,by omega⟩ hx hy

theorem ready {A B : Word} {i : Bit} {t u : Tree} (h : (Tree.ask i t u).fresh A B = true) :
    i ∈ B ∧ i ∉ A ∧ t.fresh A (B.erase i) = true ∧ u.fresh (insert i A) B = true := by
  simpa only [Tree.fresh,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h

theorem low_bound {t : Tree} {A B : Word} {d : ℕ} (sub : A ⊆ B)
    (ok : t.fresh A B = true) (dim : B.card = A.card+d) (h : d ≤ 4) :
    low (2^d) (yesCount A B) ≤ t.penalty A B := by
  induction t generalizing A B d with
  | leaf =>
    have s : size A B = 2^d := by rw [size_eq A B sub];congr 1;omega
    rw [Tree.penalty,s]
    exact low_stop d _ h ((smaller A B).trans s.le)
  | ask i u v left right =>
    obtain ⟨hi,hx,lo,up⟩ := ready ok
    have l := subset_erase.mpr ⟨sub,hx⟩
    have r := insert_subset hi sub
    have a := card_insert_of_not_mem hx
    have b := card_erase_of_mem hi
    have c := card_le_card r
    cases d with
    | zero => omega
    | succ k =>
      have ll : (B.erase i).card = A.card+k := by omega
      have rr : B.card = (insert i A).card+k := by omega
      have d1 := left l lo ll (by omega)
      have d2 := right r up rr (by omega)
      have sx : size A (B.erase i) = 2^k := by rw [size_eq _ _ l]; congr 1; omega
      have sy : size (insert i A) B = 2^k := by rw [size_eq _ _ r]; congr 1; omega
      have p := low_pay k _ _ h ((smaller _ _).trans sx.le) ((smaller _ _).trans sy.le)
      rw [counts] at p
      have s : size A B = 2^(k+1) := by rw [size_eq _ _ sub];congr 1;omega
      rw [Tree.penalty,s]
      exact p.trans (Nat.add_le_add (Nat.add_le_add_left d1 _) d2)

end Direct.Six
