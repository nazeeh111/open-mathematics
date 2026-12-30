import StairAccept
import StairSize
import StairTrial
import StairPenalty

/-! Fixed-size certificates for all sharp staircase splits. Each
has five records. Every integer entry in those records is bounded
by a board dimension, even though the number of grids can grow
exponentially in the binary input length. -/

namespace PalletLoading.Support.Sampling.Profile.Runs
open Stairs Fifteen Progression AxisChange

variable {d g q e : ℕ}

theorem canonical (p : Parameters d g q e) (i : Fin 5) : (steps d g q e i).Canonical := by
  have ne : d≠1 := by have := p.large; omega
  fin_cases i <;> simp [Run.Canonical,steps,ne]

theorem bounded (p : Parameters d g q e) (fit : e≤q) (i : Fin 5) :
    Run.Bounded (width d g) (board d g) (steps d g q e i) :=
  Run.size_bound (Scale.ha _ _) (Scale.hb _ _) (step_good p fit i) (canonical p i)

/-- The generated records are accepted exactly when a packing
exists at these two orientation counts. -/
theorem exact_five (p : Parameters d g q e) :
    let W := width d g
    let H := board d g
    let a := short d g
    let b := long d g
    let k := horizontal d g q e
    let l := vertical d q e
    (check W H a b k l (steps d g q e)=true ↔ e≤q) ∧
    ((∃ R : Fin 5 → Run, (∀ i, Run.Bounded W H (R i)) ∧ check W H a b k l R=true)
      ↔ RealSplit W H a b k l) := by
  exact ⟨⟨fun h => p.attainable.mp (sound h),accepted p⟩,
    ⟨fun ⟨_,_,h⟩ => sound h,fun h => ⟨_,bounded p (p.attainable.mp h),
      accepted p (p.attainable.mp h)⟩⟩⟩

/-- The concrete five-record sequence and all unrestricted grid
layouts are compared at the same binary input and the same split. -/
theorem simultaneous (n : ℕ) :
    let L := 2^(4*n+6)
    ∃ W H a b k l M : ℕ,
      (0<a ∧ a<b ∧ b≤W ∧ b≤H ∧ W<L ∧ H<L ∧ 0<k ∧ 0<l ∧ k+l+1<L) ∧
      (∃ R : Fin 5 → Run, (∀ i, Run.Bounded W H (R i)) ∧
        check W H a b k l R=true ∧ (∑ i, (R i).times)=M) ∧
      2^n<M ∧ Minimum W H a b k l M ∧
      (∀ K, RealSplit W H a b K l ↔ K≤k) ∧
      (∀ K, Guillotine W H a b K l ↔ K+2^n≤k) ∧
      (∀ t, RealPacks W H a b t ↔ t≤k+l+1) := by
  let m := 2^n
  let d := 2*m+1
  let g := m+1
  have pos : 0<m := by unfold m; positivity
  have hd : 3≤d := by unfold d; omega
  have p : Parameters d g m m :=
    ⟨⟨hd,Nat.succ_pos _⟩,pos,by unfold d; omega,Nat.lt_succ_self _⟩
  obtain ⟨_,f,u,minimum,opt⟩ := penalty m pos
  have a : short d g>0 := Scale.ha _ _
  have ab : short d g<long d g := by
    have := p.toScale.shift
    have := p.positive
    omega
  have w : long d g≤width d g := by
    have w := p.toScale.triangle.long
    have slots : 0<g*(d-1) := Nat.mul_pos p.positive (by omega)
    apply le_trans _ (Nat.div_mul_le_self _ (long d g))
    rw [w]
    exact Nat.le_mul_of_pos_left _ slots
  have h : long d g≤board d g :=
    (Nat.le_mul_of_pos_left _ p.toScale.hd).trans (Nat.le_add_right _ _)
  have upper : short d g≤6*m^2 := by
    have y : g≤2*m := by unfold g; omega
    have z : d-1=2*m := by unfold d; omega
    have lower := Nat.mul_pos pos pos
    unfold short
    linarith only [Nat.mul_le_mul (le_of_eq z) y,lower]
  have product : d*g≤6*m^2 := by
    have x : d≤3*m := by unfold d; omega
    have y : g≤2*m := by unfold g; omega
    linarith only [Nat.mul_le_mul x y]
  have inc : m^2≤m^3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ pos
  have more : m^3≤m^4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ pos
  have low : m≤m^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ pos
  have inside : width d g<64*m^4 := by
    unfold width
    linarith only [Nat.mul_le_mul product upper,pos,low,inc,more]
  have top : board d g<64*m^4 := by
    have x : d≤3*m := by unfold d; omega
    have y : long d g≤7*m^2 := by unfold long; omega
    unfold board
    linarith only [Nat.mul_le_mul x y,upper,inc,more,low,pos]
  have size : horizontal d g m m+vertical d m m+1<64*m^4 := by
    have gap := p.gap
    rw [show g-m=1 by unfold g; omega] at gap
    have x : d+2≤5*m := by unfold d; omega
    have y : g≤2*m := by unfold g; omega
    have s : (d-1)*g≤6*m^2 :=
      (Nat.mul_le_mul_right g (Nat.sub_le d 1)).trans product
    linarith only [gap,Nat.mul_le_mul x s,y,pos,low,inc,more]
  have kh : 0<horizontal d g m m := by unfold horizontal; omega
  have lv : 0<vertical d m m := Nat.mul_pos p.toScale.hd
    (pos.trans_le (Nat.le_add_left _ _))
  have bound : (2:ℕ)^(4*n+6)=64*m^4 := by
    rw [show 4*n+6=6+n*4 by omega,pow_add,pow_mul]
    rfl
  dsimp only
  rw [bound]
  refine ⟨width d g,board d g,short d g,long d g,
    horizontal d g m m,vertical d m m,3*d+2,
    ⟨a,ab,w,h,inside,top,kh,lv,size⟩,
    ⟨steps d g m m,bounded p le_rfl,accepted p le_rfl,step_count _ _ _ _⟩,
    ?_,minimum,f,u,opt⟩
  change m<3*d+2
  unfold d
  omega

#print axioms bounded
#print axioms exact_five
#print axioms simultaneous
end PalletLoading.Support.Sampling.Profile.Runs
