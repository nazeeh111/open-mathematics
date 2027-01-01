import ShellTiles
import CentralBoard
import KernelFill

/-!
A partial decision algorithm on the original pallet inputs. The closed
form never enumerates the shells or tiles. A successful shape test gives
both answers for every requested number of tiles.
-/

namespace PalletLoading.Shells
open Lines Grids Samples

variable {W H a b A B u v n d q : ℕ} {answer : Bool}

private theorem small (hd : 2 ≤ d) : d < d*(d+1) := by
  calc
    d = d*1 := by simp
    _ < d*(d+1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

theorem exact_iff (hd : 2 ≤ d) :
    RealPacks (width d q) (height d q) d (d+1) n ↔ n ≤ capacity d q := by
  constructor
  · intro p
    have h := Central.area_le p
    rw [area_exact] at h
    have hp := small hd
    have aux := (Nat.le_div_iff_mul_le (show 0 < d*(d+1) by omega)).mpr h
    exact aux.trans_eq (Central.divide rfl hp)
  · exact restrict (packed d hd (fun _ => 1) (fun _ => (show 1 ≤ d by omega)) q)

def identify (W H a b n : ℕ) : Option Bool :=
  let q := H/(a*(a+1))
  if 2 ≤ a ∧ b = a+1 ∧ W = width a q ∧ H = height a q
    then some (decide (n ≤ capacity a q))
    else none

theorem recognized (hd : 2 ≤ d) (q n : ℕ) :
    identify (width d q) (height d q) d (d+1) n =
      some (decide (n ≤ capacity d q)) := by
  have z : height d q/(d*(d+1)) = q :=
    Central.divide (by unfold height; ring) (small hd)
  simp [identify,z,hd]

theorem identifies_iff :
    identify W H a b n = some answer ↔
    ∃ q, 2 ≤ a ∧ b = a+1 ∧ W = width a q ∧ H = height a q ∧
      answer = decide (n ≤ capacity a q) := by
  constructor
  · simp only [identify]
    split
    · rename_i h
      intro e
      exact ⟨_,h.1,h.2.1,h.2.2.1,h.2.2.2,(Option.some.inj e).symm⟩
    · simp
  · rintro ⟨q,hd,rfl,rfl,rfl,rfl⟩
    exact recognized hd q n

def read (A B u v n : ℕ) : Option Bool :=
  let g := u.gcd v
  identify (max (A/g) (B/g)) (min (A/g) (B/g))
    (min (u/g) (v/g)) (max (u/g) (v/g)) n

private theorem ordered :
    RealPacks W H a b n ↔ RealPacks (max W H) (min W H) (min a b) (max a b) n := by
  have walls : RealPacks W H a b n ↔ RealPacks H W a b n :=
    ⟨Waste.transpose,Waste.transpose⟩
  have tiles (x y : ℕ) : RealPacks x y a b n ↔ RealPacks x y b a n := by
    constructor <;> rintro ⟨w,h,orient,fit⟩ <;> exact ⟨w,h,fun i => (orient i).symm,fit⟩
  rcases le_total H W with e|e
  · rw [max_eq_left e,min_eq_right e]
    rcases le_total a b with t|t
    · rw [min_eq_left t,max_eq_right t]
    · rw [min_eq_right t,max_eq_left t]
      exact tiles W H
  · rw [max_eq_right e,min_eq_left e,walls]
    rcases le_total a b with t|t
    · rw [min_eq_left t,max_eq_right t]
    · rw [min_eq_right t,max_eq_left t]
      exact tiles H W

/-- Every returned Boolean decides the original real-coordinate problem. -/
theorem original_iff (hu : 0 < u) (h : read A B u v n = some answer) :
    RealPacks A B u v n ↔ answer = true := by
  rw [normalize_gcd hu,ordered]
  unfold read at h
  obtain ⟨k,hd,side,w,z,rfl⟩ := identifies_iff.mp h
  rw [side,w,z,exact_iff hd,decide_eq_true_eq]

/-- Consecutive pairs of lower row counts sum to d. Every pair
may be chosen independently. Index zero is the innermost shell. -/
def paired (d : ℕ) (k : ℕ → ℕ) (i : ℕ) :=
  if i%2=0 then k (i/2) else d - k (i/2)

theorem center (d m : ℕ) (k : ℕ → ℕ) (hk : ∀ i, k i ≤ d) :
    levels (paired d k) (2*m) = d*m := by
  induction m with
  | zero => simp [levels]
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega,levels,levels,ih,Nat.mul_succ]
    simp only [paired,show (2*m+1)/2=m by omega,show 2*m/2=m by omega]
    have := hk m
    split_ifs <;> omega

theorem centered (hd : 2 ≤ d) {k : ℕ → ℕ} (hk : ∀ i, k i ≤ d) (m : ℕ) :
    Panel (width d (2*m)) (height d (2*m)) d (d+1)
      ⟨(2*m+1)*(d+1),m*(d*(d+1)),1,d⟩ (grids d (paired d k) (2*m)) := by
  have p := nested d hd (paired d k)
    (by intro i; unfold paired; have := hk (i/2); split <;> omega) (2*m)
  rw [gap,center d m k hk,show d*m*(d+1) = m*(d*(d+1)) by ring] at p
  exact p

theorem three_four (m : ℕ) :
    Panel (12*(2*m)+5) (12*(2*m)+3) 3 4
      ⟨4*(2*m+1),12*m,1,3⟩ (grids 3 (paired 3 (fun _ => 2)) (2*m)) := by
  have p := centered (d:=3) (by decide) (k:=fun _ => 2)
    (fun _ => (show 2 ≤ 3 by decide)) m
  norm_num [width,height] at p ⊢
  ring_nf at p ⊢
  exact p

example : read 29 27 3 4 65 = some true := by decide
example : read 29 27 3 4 66 = some false := by decide
example : read 136 148 20 15 65 = some true := by decide
example : read 29 26 3 4 65 = none := by decide

set_option exponentiation.threshold 1100 in
set_option maxRecDepth 4096 in
example : read (12*(6*2^1025)+5) (12*(6*2^1025)+3) 3 4
    (12*(6*2^1025)^2+8*(6*2^1025)+1) = some true := by decide

#print axioms Panel.wrap
#print axioms grid_count
#print axioms nested
#print axioms packed
#print axioms centered
#print axioms three_four
#print axioms exact_iff
#print axioms identifies_iff
#print axioms original_iff

end PalletLoading.Shells
