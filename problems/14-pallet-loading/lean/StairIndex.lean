import StairWeights

/-! Every slicing tree at height a multiple of d has an integer
C controlling both dimension sums. Across a vertical cut add the
two indices. Across a horizontal cut at a multiple of d take the
larger one. A cut at any other height loses a level of width. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs.Tree

structure Index (d W H k l C : ℕ) : Prop where
  top : verticalSum d k l≤H*C
  odd : ¬d+1∣H → verticalSum d k l+d*C≤H*C+W
  side : horizontalSum d k l+d*(d-1)*C≤H/d*W+(d-1)*W

variable {d W H U V k l K L C E : ℕ}

private theorem together (x : Index d W H k l C) (y : Index d U H K L E) :
    Index d (W+U) H (k+K) (l+L) (C+E) := by
  constructor
  · rw [add_v,mul_add H]
    exact Nat.add_le_add x.top y.top
  · intro odd
    rw [add_v]
    linarith only [x.odd odd,y.odd odd]
  · rw [add_h]
    linarith only [x.side,y.side]

private theorem raise (x : Index d W H k l C) (div : d∣H) (le : C≤E)
    (odd : ¬d+1∣H) : verticalSum d k l+d*E≤H*E+W := by
  have pos : 0<H := Nat.pos_of_ne_zero (by intro z; rw [z] at odd; exact odd (dvd_zero _))
  have high := Nat.le_of_dvd pos div
  have incr := Nat.mul_le_mul_left (H-d) le
  rw [Nat.sub_mul,Nat.sub_mul] at incr
  have c := Nat.mul_le_mul_right C high
  have e := Nat.mul_le_mul_right E high
  have := x.odd odd
  omega

private theorem integral (hd : 2≤d) (a : Tree d d (d-1) (d+1) W H k l)
    (b : Tree d d (d-1) (d+1) W V K L) (h : d∣H) (v : d∣V)
    (x : Index d W H k l C) (y : Index d W V K L E) :
    Index d W (H+V) (k+K) (l+L) (max C E) := by
  have high₁ := (x.top.trans (Nat.mul_le_mul_left _ (le_max_left C E)))
  have high₂ := (y.top.trans (Nat.mul_le_mul_left _ (le_max_right C E)))
  have sum := Nat.mul_le_mul_right W (more (show 0<d by omega) H V)
  constructor
  · rw [add_v,add_mul]
    exact Nat.add_le_add high₁ high₂
  · intro odd
    rw [add_v]
    by_cases z : d+1∣H
    · have low : ¬d+1∣V := fun f => odd (dvd_add z f)
      linarith only [high₁,raise y v (le_max_right C E) low]
    · linarith only [high₂,raise x h (le_max_left C E) z]
  · rw [add_h]
    rcases le_total C E with h|h
    · rw [max_eq_right h]
      linarith only [sum,(limits hd a).2,y.side]
    · rw [max_eq_left h]
      linarith only [sum,(limits hd b).2,x.side]

private theorem strict_loss (total : d∣H+V) (notBoth : ¬(d∣H ∧ d∣V)) :
    H/d+V/d+1≤(H+V)/d := by
  have u := Nat.div_add_mod H d
  have v := Nat.div_add_mod V d
  have eq := Nat.div_add_mod (H+V) d
  rw [Nat.mod_eq_zero_of_dvd total,add_zero] at eq
  have left : H%d≠0 ∨ V%d≠0 := by
    by_cases z : H%d=0
    · exact Or.inr fun s => notBoth ⟨Nat.dvd_of_mod_eq_zero z,Nat.dvd_of_mod_eq_zero s⟩
    · exact Or.inl z
  apply Nat.succ_le_of_lt
  apply lt_of_not_ge
  intro bad
  have t := Nat.mul_le_mul_left d bad
  rw [mul_add] at t
  omega

private theorem fractional (hd : 2≤d) (a : Tree d d (d-1) (d+1) W H k l)
    (b : Tree d d (d-1) (d+1) W V K L) (total : d∣H+V) (notBoth : ¬(d∣H ∧ d∣V)) :
    Index d W (H+V) (k+K) (l+L) (W/(d-1)) := by
  refine ⟨(limits hd (a.above b)).1,uneven hd (a.above b),?_⟩
  rw [add_h]
  have cost : (d-1)*(W/(d-1))≤W := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have adjust := congrArg (fun z => z*W) (show d-1+1=d by omega)
  linarith only [(limits hd a).2,(limits hd b).2,adjust,Nat.mul_le_mul_left d cost,
    Nat.mul_le_mul_right W (strict_loss total notBoth)]

theorem index (hd : 2≤d) (p : Tree d d (d-1) (d+1) W H k l) :
    d∣H → ∃ C, Index d W H k l C := by
  have pos : 0<d := by omega
  induction p with
  | empty W H =>
    intro _
    refine ⟨0,?_,?_,?_⟩ <;> simp [verticalSum,horizontalSum]
  | hor =>
    intro _
    refine ⟨1,?_,?_,?_⟩
    · simp [verticalSum]
    · simp [verticalSum,add_comm]
    · simp [horizontalSum,Nat.div_self pos,mul_comm d (d-1)]
  | ver =>
    intro h
    have no : ¬d∣d+1 := by
      intro e
      have least := Nat.le_of_dvd (by decide : 0<1) ((Nat.dvd_add_right (dvd_refl d)).mp e)
      omega
    exact False.elim (no h)
  | beside _ _ x y =>
    intro h
    obtain ⟨_,a⟩ := x h
    obtain ⟨_,b⟩ := y h
    exact ⟨_,together a b⟩
  | @above W H V k l K L a b x y =>
    intro t
    by_cases both : d∣H ∧ d∣V
    · obtain ⟨_,p⟩ := x both.1
      obtain ⟨_,q⟩ := y both.2
      exact ⟨_,integral hd a b both.1 both.2 p q⟩
    · exact ⟨_,fractional hd a b t both⟩

#print axioms index
end PalletLoading.Support.Sampling.Profile.Stairs.Tree
