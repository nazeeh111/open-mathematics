import Std

/-! The signed residue test for a finite cell list. The list of signed
    entries plus the four half-period markers must be a permutation of
    the entire torus. We prove this using one bit per residue, and a
    separate exact check of the number of entries. No sorting oracle. -/
namespace Nets.Certificate

def mask : List Nat → Nat
  | [] => 0
  | x :: l => 2^x ||| mask l

theorem mask_append (u v : List Nat) : mask (u++v) = mask u ||| mask v := by
  induction u with
  | nil => simp [mask]
  | cons x u ih => simp only [List.cons_append,mask,ih,Nat.or_assoc]

theorem mask_mem (l : List Nat) (i : Nat) :
    (mask l).testBit i = true ↔ i∈l := by
  induction l with
  | nil => simp [mask]
  | cons x u ih =>
    simp only [mask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons]
    simp only [eq_comm (a:=x)]

theorem exact_list {u v : List Nat} (nd : u.Nodup) (size : u.length=v.length)
    (all : ∀ i ∈ u, i∈v) : v.Perm u := by
  induction u generalizing v with
  | nil =>
    have t : v=[] := List.eq_nil_of_length_eq_zero size.symm
    rw [t]
  | cons x u ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    have hx := all x (by simp)
    have a : (v.erase x).Perm u := by
      apply ih nd
      · rw [List.length_erase_of_mem hx]
        simp only [List.length_cons] at size
        omega
      · intro i h
        have ne : i≠x := by intro e; rw [e] at h; exact no h
        exact (List.mem_erase_of_ne ne).mpr (all i (by simp [h]))
    exact (List.perm_cons_erase hx).trans (.cons x a)

theorem complete {l : List Nat} {n : Nat} (size : l.length=n)
    (all : mask l=2^n-1) : l.Perm (List.range n) := by
  apply exact_list List.nodup_range (by simp [size])
  intro i hi
  apply (mask_mem l i).mp
  rw [all,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (List.mem_range.mp hi)

/-- A, B are half-periods. The chart offset is subtracted from each
    translated cell, taking residues in [0,2A) and [0,2B). -/
structure Chart where
  a : Nat
  b : Nat
  u : Nat
  v : Nat

def Chart.total (c : Chart) := (2*c.a)*(2*c.b)
def Chart.code (c : Chart) (x y : Nat) := x*(2*c.b)+y
def Chart.fixed (c : Chart) :=
  [c.code 0 0, c.code 0 c.b, c.code c.a 0, c.code c.a c.b]

def Chart.pair (c : Chart) (x y : Nat) :=
  let m := 2*c.a
  let n := 2*c.b
  let i := (x+(m-c.u%m))%m
  let j := (y+(n-c.v%n))%n
  [c.code i j, c.code ((m-i)%m) ((n-j)%n)]

/-- One diagonal run consists of n cells starting at (x,y), separated by (1,1). -/
structure Run where
  x : Nat
  y : Nat
  n : Nat

def along (c : Chart) (x y : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => c.pair (x+k) (y+k) ++ along c x y k

def codes (c : Chart) (r : Run) := along c r.x r.y r.n

def entries (c : Chart) (sheet : List Run) :=
  c.fixed ++ sheet.flatMap (codes c)

def count : List Run → Nat
  | [] => 0
  | r::t => r.n + count t

theorem along_size (c : Chart) (x y k : Nat) : (along c x y k).length=2*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [along,List.length_append,ih]
    have e : (c.pair (x+k) (y+k)).length=2 := rfl
    omega

theorem entries_size (c : Chart) (l : List Run) :
    (entries c l).length=4+2*(count l) := by
  have sized : (l.flatMap (codes c)).length=2*(count l) := by
    induction l with
    | nil => rfl
    | cons r l ih =>
      rw [List.flatMap_cons,List.length_append,ih,codes,along_size,count]
      omega
  rw [entries,List.length_append,sized]
  rfl

def row_masks (c : Chart) : List Run → Nat
  | [] => 0
  | r::t => mask (codes c r) ||| row_masks c t

theorem row_masks_eq (c : Chart) (l : List Run) :
    mask (l.flatMap (codes c))=row_masks c l := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [List.flatMap_cons,mask_append,ih,row_masks]

def good (c : Chart) (l : List Run) :=
  (mask c.fixed ||| row_masks c l) = 2^c.total-1

instance (c : Chart) (l : List Run) : Decidable (good c l) := by
  unfold good
  infer_instance

def covers (c : Chart) (sheet : List Run) :=
  (entries c sheet).Perm (List.range c.total)

theorem certify (c : Chart) (l : List Run) (area : 4+2*(count l)=c.total)
    (ok : good c l) : covers c l := by
  apply complete ((entries_size c l).trans area)
  rw [entries,mask_append,row_masks_eq]
  exact ok

#print axioms certify
end Nets.Certificate
