import CellConvolution
import CellProduct

/-!
For two lists of interior tile origins with distinct slots in each
orientation, the full set of southwest tests is equivalent to covering
the remainder of the window with exactly the indicated multiplicities.
This includes negative entries in the proposed remainder.
-/
namespace PalletLoading.Cells

abbrev Origin := ℕ × ℕ

def Fits (W H u v : ℕ) (s : List Origin) : Prop :=
  ∀ p ∈ s, p.1+u ≤ W ∧ p.2+v ≤ H

def tiles (u v : ℕ) : List Origin → Board
  | [] => fun _ _ => 0
  | p::s => fun i j => rect p.1 p.2 u v i j + tiles u v s i j

def contribution (m n x y : ℕ) : List Origin → ℤ
  | [] => 0
  | p::s => hit m x p.1 * hit n y p.2 + contribution m n x y s

def addresses (m n x y : ℕ) (p : Origin) : Prop :=
  p.1 % m = x % m ∧ p.2 % n = y % n

def uniqueSlots (m n : ℕ) (s : List Origin) : Prop :=
  s.Pairwise (fun p q => ¬ addresses m n p.1 p.2 q)

/-- At the addressed residues, return the two start thresholds.
An absent slot gives two false bits. -/
def originBits (m n x y : ℕ) : List Origin → Bool × Bool
  | [] => (false,false)
  | p::s =>
    if p.1 % m = x % m ∧ p.2 % n = y % n then (decide (p.1 ≤ x),decide (p.2 ≤ y))
    else originBits m n x y s

variable {a b W H u v x y m n : ℕ} {p : Origin} {s : List Origin}

theorem miss (h : ¬ addresses m n x y p) : hit m x p.1 * hit n y p.2 = 0 := by
  unfold addresses at h
  unfold hit
  by_cases c : p.1 % m = x % m
  · have d : p.2 % n ≠ y % n := fun e => h ⟨c,e⟩
    simp [d]
  · simp [c]

theorem contribution_zero (h : ∀ p ∈ s, ¬ addresses m n x y p) :
    contribution m n x y s = 0 := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    rw [contribution,miss (h p (List.mem_cons_self)),zero_add]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

def tileTest (m n x y : ℕ) (s : List Origin) : ℤ :=
  let z := originBits m n x y s
  joint z.1 z.2

theorem contribution_bits (h : uniqueSlots m n s) (x y : ℕ) :
    contribution m n x y s = tileTest m n x y s := by
  unfold uniqueSlots at h
  induction s with
  | nil => rfl
  | cons p s ih =>
    obtain ⟨diff,h'⟩ := List.pairwise_cons.mp h
    by_cases address : p.1 % m = x % m ∧ p.2 % n = y % n
    · have hz : ∀ q ∈ s, ¬ addresses m n x y q := by
        intro q hq e
        exact diff q hq ⟨e.1.trans address.1.symm,e.2.trans address.2.symm⟩
      rw [contribution,contribution_zero hz,add_zero,tileTest,originBits,if_pos address]
      by_cases hp : p.1 ≤ x <;> by_cases hq : p.2 ≤ y <;>
        simp [joint,hit,hp,hq,address.1,address.2]
    · rw [contribution,miss address,zero_add,ih h']
      simp only [tileTest,originBits,if_neg address]

theorem moment_tiles (h : Fits W H u v s) (smx : x < a*b) (smy : y < a*b)
    (cop : a.Coprime b) (order : (u=b ∧ v=a) ∨ (u=a ∧ v=b)) :
    moment a b W H x y (tiles u v s) = contribution v u x y s := by
  induction s with
  | nil => simp [tiles,contribution,moment,slide]
  | cons p s ih =>
    have hs : Fits W H u v s := fun q hq => h q (List.mem_cons_of_mem _ hq)
    obtain ⟨hp,hq⟩ := h p List.mem_cons_self
    rw [tiles,moment_add,ih hs,contribution]
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [tileA cop smx smy hp hq]
    · rw [tileB cop smx smy hp hq]

/-- The prescribed pieces can be subtracted formally. Agreement with
the remainder is equivalent to exact single coverage with them added. -/
theorem exact_cover (cop : a.Coprime b) (w : W < a*b) (h : H < a*b)
    {A B : List Origin} (fa : Fits W H b a A) (fb : Fits W H a b B)
    (ua : uniqueSlots a b A) (ub : uniqueSlots b a B) (prescribed : Board) :
    (∀ i < W, ∀ j < H, tiles b a A i j + tiles a b B i j + prescribed i j = 1) ↔
    ∀ x < W, ∀ y < H,
      tileTest a b x y A + tileTest b a x y B =
        moment a b W H x y (fun i j => 1 - prescribed i j) := by
  let f : Board := fun i j => tiles b a A i j + tiles a b B i j
  let g : Board := fun i j => 1 - prescribed i j
  have eval (x : ℕ) (hx : x < W) (y : ℕ) (hy : y < H) :
      moment a b W H x y f = tileTest a b x y A + tileTest b a x y B := by
    have smallX := hx.trans w
    have smallY := hy.trans h
    unfold f
    rw [moment_add,moment_tiles fa smallX smallY cop (.inl ⟨rfl,rfl⟩),
      moment_tiles fb smallX smallY cop (.inr ⟨rfl,rfl⟩),contribution_bits ua,contribution_bits ub]
  constructor
  · intro fill x hx y hy
    have e : Agree W H f g := by
      intro i hi j hj
      have := fill i hi j hj
      unfold f g
      omega
    exact (eval x hx y hy).symm.trans (moment_congr e _ _ _ _)
  · intro tests i hi j hj
    have e : Agree W H f g := triangular (a:=a) (b:=b)
      (fun x hx y hy => (eval x hx y hy).trans (tests x hx y hy))
    have eq := e i hi j hj
    unfold f g at eq
    omega

end PalletLoading.Cells
