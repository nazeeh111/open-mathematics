import Modular

namespace Legendre.Six
open Finset

abbrev Place := Option (Fin 6 × Fin 6)

theorem powers {n : ℕ} {x : ZMod n → ℤ} (h : Fixed x 64)
    (i : ZMod n) (k : ℕ) : x (64^k*i) = x i :=
  Nat.rec (by simp) (fun k ih =>
    (show x (64^(k+1)*i) = x (64 * (64^k*i)) by rw [pow_succ', mul_assoc]).trans
      ((h _).trans ih)) k

theorem sum6 (f : Fin 6 → ℤ) (odd : ∀ i, f i % 2 = 1) : (∑ i, f i) % 2 = 0 := by
  have e : (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
    simp [show (univ : Finset (Fin 6)) = {0,1,2,3,4,5} by decide, add_assoc]
  have h0 := odd 0
  have h1 := odd 1
  have h2 := odd 2
  have h3 := odd 3
  have h4 := odd 4
  have h5 := odd 5
  omega

theorem congr6 {a b c : ℤ} (e : a=b+6*c) (h : c%2=0) : a%12=b%12 := by
  have hc : 6*c = c/2*12 := by omega
  rw [e, hc, Int.add_mul_emod_self]

namespace N111

/-- The 3 fibers, one fixed point and six 64-orbits per fiber. -/
def idx (x : ZMod 3 × Place) : ZMod 111 :=
  ↑(37*x.1.val + (match x.2 with
    | none => 0
    | some (i,j) => 3*2^i.val*64^j.val : ℕ))

def labels : List Place :=
  [none, some (4,1), some (5,1), some (0,0), some (0,2), some (3,5), some (1,0), some (0,1), some (1,2), some (2,4), some (4,5), some (4,0), some (2,0), some (3,3), some (1,1), some (5,3), some (2,2), some (5,2), some (3,4), some (3,1), some (5,5), some (2,5), some (5,0), some (1,4), some (3,0), some (2,3), some (4,3), some (4,2), some (2,1), some (1,5), some (0,4), some (1,3), some (3,2), some (0,5), some (0,3), some (5,4), some (4,4)]

def read (x : ZMod 111) : ZMod 3 × Place :=
  (↑x.val, labels.getD (x.val % 37) none)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem read_idx : ∀ p, read (idx p) = p := by decide

noncomputable def coords : (ZMod 3 × Place) ≃ ZMod 111 :=
  Equiv.ofBijective idx
    ((Fintype.bijective_iff_injective_and_card _).mpr
     ⟨Function.LeftInverse.injective read_idx, by simp [Place, ZMod.card]⟩)

abbrev π := modThree

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem proj_idx : ∀ t u, π (idx (t,u)) = t := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem orbit_idx : ∀ (t : ZMod 3) (i j : Fin 6),
    idx (t,some (i,j)) = 64^j.val * idx (t,some (i,0)) := by decide

theorem shape (x : ZMod 111 → ℤ) (h : Fixed x 64) (s : ZMod 3) :
    project π x s = x (idx (s,none)) +
      6 * ∑ i : Fin 6, x (idx (s,some (i,0))) :=
  calc
    _ = ∑ t : ZMod 3, ∑ u : Place, if t = s then x (idx (t,u)) else 0 :=
      (Equiv.sum_comp coords (fun i => if π i = s then x i else 0)).symm.trans
        ((Fintype.sum_prod_type _).trans (sum_congr rfl fun t _ => sum_congr rfl fun u _ => by
          change (if π (idx (t,u)) = s then x (idx (t,u)) else 0) = _
          rw [proj_idx]))
    _ = ∑ u : Place, x (idx (s,u)) :=
      sum_comm.trans (by simp)
    _ = _ := (Fintype.sum_option _).trans
      (congrArg (x (idx (s,none)) + ·) ((Fintype.sum_prod_type _).trans
        (calc
          _ = ∑ i : Fin 6, ∑ _ : Fin 6, x (idx (s,some (i,0))) :=
            sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
              (congrArg x (orbit_idx s i j)).trans (powers h _ j.val)
          _ = _ := by simp [mul_sum])))

theorem residue {x : ZMod 111 → ℤ} (h : Fixed x 64)
    (hx : ∀ i, Sign3 (x i)) (s : ZMod 3) :
    project π x s % 12 = 1 ∨ project π x s % 12 = 11 ∨
    project π x s % 12 = 3 ∨ project π x s % 12 = 9 := by
  have odd : ∀ i, x i % 2 = 1 := by
    intro i
    have hi := hx i
    unfold Sign3 at hi
    omega
  have v := sum6 (fun i => x (idx (s,some (i,0)))) (fun _ => odd _)
  have hv := hx (idx (s,none))
  unfold Sign3 at hv
  rw [congr6 (shape x h s) v]
  rcases hv with p | p | p | p <;> rw [p] <;> decide

end N111

namespace N333

/-- The 9 fibers, one fixed point and six 64-orbits per fiber. -/
def idx (x : ZMod 9 × Place) : ZMod 333 :=
  ↑(37*x.1.val + (match x.2 with
    | none => 0
    | some (i,j) => 9*2^i.val*64^j.val : ℕ))

def labels : List Place :=
  [none, some (2,3), some (3,3), some (4,1), some (4,3), some (1,1), some (5,1), some (4,2), some (5,3), some (0,0), some (2,1), some (2,2), some (0,2), some (1,5), some (5,2), some (3,5), some (0,4), some (3,4), some (1,0), some (1,3), some (3,1), some (0,1), some (3,2), some (5,5), some (1,2), some (0,5), some (2,5), some (2,4), some (0,3), some (5,0), some (4,5), some (5,4), some (1,4), some (4,0), some (4,4), some (3,0), some (2,0)]

def read (x : ZMod 333) : ZMod 9 × Place :=
  (↑x.val, labels.getD (x.val % 37) none)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem read_idx : ∀ p, read (idx p) = p := by decide

noncomputable def coords : (ZMod 9 × Place) ≃ ZMod 333 :=
  Equiv.ofBijective idx
    ((Fintype.bijective_iff_injective_and_card _).mpr
     ⟨Function.LeftInverse.injective read_idx, by simp [Place, ZMod.card]⟩)

abbrev π := cut9.toAddMonoidHom

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem proj_idx : ∀ t u, π (idx (t,u)) = t := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem orbit_idx : ∀ (t : ZMod 9) (i j : Fin 6),
    idx (t,some (i,j)) = 64^j.val * idx (t,some (i,0)) := by decide

theorem shape (x : ZMod 333 → ℤ) (h : Fixed x 64) (s : ZMod 9) :
    project π x s = x (idx (s,none)) +
      6 * ∑ i : Fin 6, x (idx (s,some (i,0))) :=
  calc
    _ = ∑ t : ZMod 9, ∑ u : Place, if t = s then x (idx (t,u)) else 0 :=
      (Equiv.sum_comp coords (fun i => if π i = s then x i else 0)).symm.trans
        ((Fintype.sum_prod_type _).trans (sum_congr rfl fun t _ => sum_congr rfl fun u _ => by
          change (if π (idx (t,u)) = s then x (idx (t,u)) else 0) = _
          rw [proj_idx]))
    _ = ∑ u : Place, x (idx (s,u)) :=
      sum_comm.trans (by simp)
    _ = _ := (Fintype.sum_option _).trans
      (congrArg (x (idx (s,none)) + ·) ((Fintype.sum_prod_type _).trans
        (calc
          _ = ∑ i : Fin 6, ∑ _ : Fin 6, x (idx (s,some (i,0))) :=
            sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
              (congrArg x (orbit_idx s i j)).trans (powers h _ j.val)
          _ = _ := by simp [mul_sum])))

theorem residue {x : ZMod 333 → ℤ} (h : Fixed x 64)
    (hx : ∀ i, x i = 1 ∨ x i = -1) (s : ZMod 9) :
    project π x s % 12 = 1 ∨ project π x s % 12 = 11 := by
  have odd : ∀ i, x i % 2 = 1 := by
    intro i
    have hi := hx i
    omega
  have v := sum6 (fun i => x (idx (s,some (i,0)))) (fun _ => odd _)
  have hv := hx (idx (s,none))
  rw [congr6 (shape x h s) v]
  rcases hv with p | p <;> rw [p] <;> decide

end N333

end Legendre.Six
