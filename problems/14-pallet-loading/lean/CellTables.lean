import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
A consecutive-sum convolution with coprime length and modulus can
be constant only on a constant input. Apply this twice to recover
a nonnegative slot table with minimum zero in the presence of an
unknown uniform contribution. Index each consecutive window by
its first residue.
-/
namespace PalletLoading.Cells

open Finset

def Repeats (n : ℕ) (f : ℕ → ℤ) : Prop := ∀ i, f (i+n) = f i

variable {a b m n : ℕ} {f : ℕ → ℤ}

theorem Repeats.multiple (h : Repeats m f) (k : ℕ) : Repeats (m*k) f := by
  induction k with
  | zero => intro i; simp
  | succ k ih =>
    intro i
    rw [Nat.mul_succ,←Nat.add_assoc,h,ih]

theorem Repeats.remainder (hm : Repeats m f) (hn : Repeats n f) : Repeats (n%m) f := by
  intro i
  rw [← hm.multiple (n/m) (i+n%m),Nat.add_assoc,Nat.mod_add_div,hn]

theorem Repeats.gcd (hm : Repeats m f) (hn : Repeats n f) : Repeats (m.gcd n) f := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
    by_cases pos : m = 0
    · simpa [pos] using hn
    rw [Nat.gcd_rec]
    exact ih _ (Nat.mod_lt _ (Nat.pos_of_ne_zero pos)) (hm.remainder hn) hm

def cycle (m n : ℕ) (f : ℕ → ℤ) (x : ℕ) : ℤ :=
  ∑ k ∈ range n, f ((x+k)%m)

theorem cycle_step (m n : ℕ) (f : ℕ → ℤ) (x : ℕ) :
    cycle m n f (x+1) + f (x%m) = cycle m n f x + f ((x+n)%m) := by
  induction n with
  | zero => simp [cycle]
  | succ n ih =>
    unfold cycle at ih ⊢
    rw [sum_range_succ,sum_range_succ,show x+1+n = x+(n+1) by omega]
    omega

theorem cycle_rigid (cop : m.Coprime n) (flat : ∀ x, cycle m n f x = cycle m n f 0)
    (i : ℕ) : f (i%m) = f 0 := by
  let g := fun j => f (j%m)
  have hm : Repeats m g := by
    intro j
    simp [g]
  have hn : Repeats n g := by
    intro j
    have h := cycle_step m n f j
    rw [flat (j+1),flat j] at h
    exact (add_left_cancel h).symm
  have one : Repeats 1 g := by
    have h := hm.gcd hn
    rw [cop.gcd_eq_one] at h
    exact h
  have zero : g i = g 0 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (one i).trans ih
  simpa only [g,Nat.zero_mod] using zero

theorem cycle_const (flat : ∀ i, f (i%m) = f 0) (n x : ℕ) :
    cycle m n f x = (n : ℤ) * f 0 := by
  simp [cycle,flat]

def mixed (a b : ℕ) (F : ℕ → ℕ → ℤ) (x y : ℕ) : ℤ :=
  cycle a b (fun i => cycle b a (F i) y) x

theorem cycle_sub (m n x : ℕ) (f g : ℕ → ℤ) :
    cycle m n (fun i => f i - g i) x = cycle m n f x - cycle m n g x := by
  simp only [cycle,sum_sub_distrib]

theorem mixed_sub (a b x y : ℕ) (F G : ℕ → ℕ → ℤ) :
    mixed a b (fun i j => F i j - G i j) x y =
      mixed a b F x y - mixed a b G x y := by
  simp only [mixed,cycle_sub]

theorem mixed_rigid (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    (F : ℕ → ℕ → ℤ) (flat : ∀ x y, mixed a b F x y = mixed a b F 0 0)
    (x y : ℕ) : F (x%a) (y%b) = F 0 0 := by
  have first (j i : ℕ) : cycle b a (F (i%a)) j = cycle b a (F 0) j := by
    apply cycle_rigid (f:=fun u => cycle b a (F u) j) cop
    intro k
    exact (flat k j).trans (flat 0 j).symm
  have scales (j : ℕ) : mixed a b F 0 j = (b : ℤ) * cycle b a (F 0) j :=
    cycle_const (f:=fun u => cycle b a (F u) j) (first j) b 0
  have unif (j : ℕ) : cycle b a (F 0) j = cycle b a (F 0) 0 := by
    apply mul_left_cancel₀ (show (b : ℤ) ≠ 0 by omega)
    rw [←scales j,←scales 0,flat 0 j]
  have second (i j : ℕ) : F (i%a) (j%b) = F (i%a) 0 :=
    cycle_rigid cop.symm (fun u => (first u i).trans ((unif u).trans (first 0 i).symm)) j
  rw [second]
  apply mul_left_cancel₀ (show (a : ℤ) ≠ 0 by omega)
  rw [←cycle_const (second x) a 0,first]
  exact cycle_const (cycle_rigid cop.symm unif) a 0

/-- The entries on canonical residues are nonnegative, with one zero. -/
def NormalTable (a b : ℕ) (F : ℕ → ℕ → ℤ) : Prop :=
  (∀ i < a, ∀ j < b, 0 ≤ F i j) ∧ ∃ i < a, ∃ j < b, F i j = 0

theorem table_unique (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    {F G : ℕ → ℕ → ℤ} (f : NormalTable a b F) (g : NormalTable a b G)
    {u v : ℤ} (equal : ∀ i j, mixed a b F i j + u = mixed a b G i j + v) :
    ∀ i < a, ∀ j < b, F i j = G i j := by
  let D := fun i j => F i j - G i j
  have flat : ∀ i j, mixed a b D i j = mixed a b D 0 0 := by
    intro i j
    unfold D
    rw [mixed_sub,mixed_sub]
    have h := equal i j
    have h' := equal 0 0
    omega
  have eq (i : ℕ) (hi : i < a) (j : ℕ) (hj : j < b) :
      F i j - G i j = F 0 0 - G 0 0 := by
    simpa only [D,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using mixed_rigid pa pb cop D flat i j
  obtain ⟨i,hi,j,hj,zeroF⟩ := f.2
  obtain ⟨k,hk,l,hl,zeroG⟩ := g.2
  have fpos := f.1 k hk l hl
  have gpos := g.1 i hi j hj
  have d := eq i hi j hj
  have e := eq k hk l hl
  intro x hx y hy
  have := eq x hx y hy
  omega

end PalletLoading.Cells
