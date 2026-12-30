import CentralPlan

/-! An explicit positive branch for arbitrary values of the two parameters.
The upper comparison in this module is the area bound alone. -/
namespace PalletLoading.Central
open Finset Lines Grids

def side (d : ℕ) := 19*d+2
def wall (d Q : ℕ) := Q*side d-30
def roof (d : ℕ) := 15*side d-7
def floorCount (d Q : ℕ) := wall d Q*roof d/(19*side d)
def lower (d Q : ℕ) := floorCount d Q-1
def allowance (d Q : ℕ) :=
  (wall d Q*roof d-(210+6*side d))/(19*side d)

structure Case (d Q : ℕ) : Prop where
  size : 3≤d
  wide : 128≤Q
  residue : Q%19=14

variable {d Q A B a c n : ℕ}

theorem Case.params (h : Case d Q) : ∃ x y : ℕ, d=3+x ∧ Q=128+19*y := by
  obtain ⟨s,w,r⟩ := h
  exact ⟨d-3,Q/19-6,by omega,by omega⟩

theorem coordinates (x y : ℕ) :
    side (3+x)=b x ∧ wall (3+x) (128+19*y)=width.val x y ∧
    roof (3+x)=height.val x y := by
  have e : side (3+x)=b x := by unfold side b; omega
  refine ⟨e,?_,?_⟩
  · have f : (128+19*y)*side (3+x)=width.val x y+30 := by
      simp only [width,Coeff.val,side]
      ring
    rw [wall,f,Nat.add_sub_cancel]
  · simp only [roof,side,height,Coeff.val,zero_mul,add_zero]
    omega

theorem area_identity (x y : ℕ) :
    width.val x y*height.val x y=(target.val x y+1)*(19*b x)+(5*b x+210) := by
  simp only [width,height,target,Coeff.val,b]
  ring

theorem divide {n t r s : ℕ} (area : n=t*s+r) (small : r<s) : n/s=t := by
  have pos : 0<s := by omega
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul pos,Nat.succ_mul]
    omega
  · rw [Nat.le_div_iff_mul_le pos]
    omega

theorem target_eq (x y : ℕ) :
    floorCount (3+x) (128+19*y)=target.val x y+1 := by
  obtain ⟨s,w,h⟩ := coordinates x y
  rw [floorCount,s,w,h]
  exact divide (area_identity x y) (by unfold b; omega)

theorem Case.area (h : Case d Q) :
    wall d Q*roof d=floorCount d Q*(19*side d)+(5*side d+210) := by
  obtain ⟨x,y,rfl,rfl⟩ := h.params
  obtain ⟨s,w,t⟩ := coordinates x y
  rw [target_eq,s,w,t]
  exact area_identity x y

theorem Case.positive (h : Case d Q) : 0<lower d Q := by
  obtain ⟨x,y,rfl,rfl⟩ := h.params
  rw [lower,target_eq,Nat.add_sub_cancel]
  simp only [target,Coeff.val]
  omega

theorem Case.loss (h : Case d Q) :
    wall d Q*roof d=lower d Q*(19*side d)+(24*side d+210) := by
  have pos := h.positive
  have e : floorCount d Q=lower d Q+1 := by unfold lower at *; omega
  rw [h.area,e,Nat.succ_mul]
  omega

/-- This is the number returned by the reader when D=30, F=7 and E=5.
Equality of the arithmetic expressions makes no optimality claim. -/
theorem Case.matches (h : Case d Q) : allowance d Q=lower d Q := by
  have e : wall d Q*roof d-(210+6*side d)=lower d Q*(19*side d)+18*side d := by
    rw [h.loss]
    omega
  exact divide e (by unfold side; omega)

theorem Case.grids (h : Case d Q) :
    Cert (wall d Q) (roof d) 19 (side d) 26 (lower d Q*(19*side d)) := by
  obtain ⟨x,y,rfl,rfl⟩ := h.params
  obtain ⟨s,w,t⟩ := coordinates x y
  rw [lower,target_eq,Nat.add_sub_cancel,s,w,t]
  exact family x y

theorem Case.fits (h : Case d Q) (want : n≤lower d Q) :
    RealPacks (wall d Q) (roof d) 19 (side d) n :=
  (h.grids.weaken le_rfl (Nat.mul_le_mul_right _ want)).sound
    (by decide) (by unfold side; omega)

theorem area_le (p : RealPacks A B a c n) : n*(a*c)≤A*B := by
  obtain ⟨Z,g⟩ := integer_boxes p
  have h := card_le_card g.sub
  unfold cover at h
  rw [card_biUnion (by intro i _ j _ ne; exact g.sep i j ne)] at h
  have ac (i : Fin n) : (Z i).cells.card = a*c := by
    rw [Box.size]
    rcases g.dir i with ⟨s,t⟩|⟨s,t⟩ <;> simp [s,t,Nat.mul_comm]
  rw [sum_congr rfl (fun i _ => ac i)] at h
  simpa [board] using h

theorem Case.interval (h : Case d Q) :
    (∀ n≤lower d Q, RealPacks (wall d Q) (roof d) 19 (side d) n) ∧
    (∀ n, RealPacks (wall d Q) (roof d) 19 (side d) n → n≤lower d Q+1) := by
  refine ⟨fun _ => h.fits,?_⟩
  intro n p
  have le : n≤floorCount d Q :=
    (Nat.le_div_iff_mul_le (by unfold side; omega : 0<19*side d)).mpr (area_le p)
  unfold lower
  omega

/-- A version with the lengths explicitly given, at the exact real-packing
predicate on the five inputs. -/
theorem affirmative (hd : 3≤d) (hQ : 128≤Q) (r : Q%19=14)
    (want : n≤((Q*(19*d+2)-30)*(15*(19*d+2)-7)/(19*(19*d+2)))-1) :
    Cert (Q*(19*d+2)-30) (15*(19*d+2)-7) 19 (19*d+2) 26 (n*(19*(19*d+2))) ∧
    RealPacks (Q*(19*d+2)-30) (15*(19*d+2)-7) 19 (19*d+2) n := by
  have h : Case d Q := ⟨hd,hQ,r⟩
  exact ⟨h.grids.weaken le_rfl (Nat.mul_le_mul_right _ want),h.fits want⟩

theorem requested :
    Cert 2860598462502 411563 19 27438 26 (2258328796832*(19*27438)) ∧
    RealPacks 2860598462502 411563 19 27438 2258328796832 :=
  affirmative (d:=1444) (Q:=104256814) (n:=2258328796832)
    (by decide) (by decide) (by decide) (by decide)

theorem requested_arithmetic :
    2860598462502*411563/(19*27438)=2258328796833 ∧
    2860598462502*411563=2258328796833*(19*27438)+137400 ∧
    2860598462502*411563=2258328796832*(19*27438)+658722 := by decide

#print axioms Case.area
#print axioms Case.loss
#print axioms Case.matches
#print axioms Case.grids
#print axioms Case.interval
#print axioms affirmative
#print axioms requested
#print axioms requested_arithmetic
end PalletLoading.Central
