import TripLag

/-! Exact distance identity and the last three-label obstruction.
The slots 0, 1, -1 use the sign convention of TripCoordinates. -/
namespace Legendre.Trip.Span
open Finset Eis
noncomputable section
set_option maxHeartbeats 1800000

def tracePair (x : I) : ℤ := 2*x.re - x.im

theorem trace_sum (f : C → I) :
    tracePair (∑ i, f i) = ∑ i, tracePair (f i) := by
  let h : I →+ ℤ := ⟨⟨tracePair, by simp [tracePair]⟩, fun a b => by
    simp only [tracePair,add_re,add_im]; ring⟩
  exact map_sum h f univ

theorem trace_add (x y : I) : tracePair (x+y) = tracePair x+tracePair y := by
  simp only [tracePair,add_re,add_im]
  ring

theorem one_dist (x : R) (s : C) :
    ∑ i, normE (x i-x (i+s)) =
        2*((powR x) 0).re - tracePair ((powR x) s) := by
  have d (a b : I) : normE (a-b)=normE a+normE b-tracePair (conjugate a*b) := by
    simp only [normE,tracePair,sub_re,sub_im,mul_re,mul_im,conj_re,conj_im]
    ring
  have q : ∑ i, normE (x (i+s)) = en x :=
    Equiv.sum_comp (Equiv.addRight s) (fun i => normE (x i))
  have v : powR x = x*adj x := rfl
  rw [v,val_en,mul_comm x,val_prod,trace_sum]
  simp only [d,sum_sub_distrib,sum_add_distrib,q]
  unfold en
  ring

def rowDist (a : SignWord) (i j : C) : ℤ :=
  normE (part a 0 i-part a 0 j) +
  normE (part a 1 i-part a 1 j) +
  normE (part a (-1) i-part a (-1) j)

theorem row_sum (a : SignWord) (s : C) :
    (∑ i, rowDist a i (i+s)) = 2*(budget a 0).re - tracePair (budget a s) := by
  simp only [rowDist,sum_add_distrib,one_dist,budget,coeff_add,add_re,trace_add]
  ring

def dist (a b : SignWord) (i j : C) : ℤ := rowDist a i j + rowDist b i j

theorem distances {a b : SignWord} (h : Full a b) {s : C} (hs : s ≠ 0) :
    ∑ i, dist a b i (i+s) = 334 := by
  have atZero : budget a 0 + budget b 0 = 167 := by
    rw [← coeff_add,full_budget h,coeff_num,if_pos rfl]
  have atS : budget a s + budget b s = 0 := by
    rw [← coeff_add,full_budget h,coeff_num,if_neg hs]
  simp only [dist,sum_add_distrib,row_sum]
  have r := congrArg Eis.re atZero
  rw [add_re,num_re] at r
  have t := congrArg tracePair atS
  rw [trace_add,show tracePair 0 = 0 by decide] at t
  linarith

inductive Label where
  | red | blue | gold
  deriving DecidableEq
open Label

def tick (a x : Label) : ℤ := if x=a then 1 else 0
def across (a b x y : Label) : ℤ := tick a x*tick b y + tick b x*tick a y
def weight (x y : Label) : ℤ := 8*across red blue x y+16*across red gold x y+15*across blue gold x y
def size (f : C → Label) (a : Label) : ℤ := ∑ i, tick a (f i)
def count (f : C → Label) (s : C) (a b : Label) : ℤ :=
  ∑ i, across a b (f i) (f (i+s))

theorem degree (f : C → Label) (s : C) (a b c : Label)
    (key : ∀ x y, across a b x y + across a c x y +
      2*(tick a x*tick a y) = tick a x+tick a y) :
    ∃ k : ℤ, 0 ≤ k ∧ count f s a b + count f s a c + 2*k = 2*size f a := by
  refine ⟨∑ i, tick a (f i)*tick a (f (i+s)), sum_nonneg (fun i _ => ?_), ?_⟩
  · simp only [tick]; split_ifs <;> decide
  have t : ∑ i, tick a (f (i+s)) = ∑ i, tick a (f i) :=
    Equiv.sum_comp (Equiv.addRight s) (fun i => tick a (f i))
  rw [count,count,← sum_add_distrib,mul_sum,← sum_add_distrib]
  simp only [key]
  rw [sum_add_distrib,t,size,two_mul]

theorem nonneg (f : C → Label) (s : C) (a b : Label) : 0 ≤ count f s a b := by
  apply sum_nonneg
  intro i _
  generalize f i=x
  generalize f (i+s)=y
  cases a <;> cases b <;> cases x <;> cases y <;> decide

theorem crossing_arithmetic {x y z u v : ℤ}
    (hx : 1 ≤ x) (hz : 0 ≤ z) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (a : x+y+2*u=18) (b : x+z+2*v=20) (c : 8*x+16*y+15*z=334) : False := by
  let t := x+2*y+2*z-42
  have e : z=2+8*t := by dsimp only [t]; linarith only [c]
  have casesT (w : ℤ) (g : z=2+8*w) : z=2 ∨ z=10 ∨ z=18 := by
    omega
  rcases casesT t e with h|h|h
  · linarith
  · have q : x+2*y=23 := by linarith
    omega
  · have q : x+2*y=8 := by linarith
    have ex : x=2 := by omega
    have ey : y=3 := by linarith
    omega

theorem stop {a b : SignWord} (h : IsPair a b) (f : C → Label)
    (sa : size f red=9) (sb : size f blue=10)
    (lab : ∀ i j, dist a b i j=weight (f i) (f j)) : False := by
  have occ (v : Label) (p : 0 < size f v) : ∃ i, f i=v := by
    apply Classical.byContradiction
    intro he
    have hz : ∀ i, f i ≠ v := not_exists.mp he
    have hzero : size f v = 0 := by simp [size,tick,hz]
    omega
  obtain ⟨i,hi⟩ := occ red (by omega)
  obtain ⟨j,hj⟩ := occ blue (by omega)
  let s := j-i
  have hs : s ≠ 0 := by
    intro e
    have r : j = i := sub_eq_zero.mp e
    rw [r,hi] at hj
    contradiction
  have pos : 1 ≤ count f s red blue := by
    have e : i+s=j := by dsimp [s]; ring
    have g : across red blue (f i) (f (i+s))=1 := by rw [hi,e,hj]; decide
    rw [← g]
    apply single_le_sum (f:=fun k => across red blue (f k) (f (k+s))) _ (mem_univ i)
    intro k _
    change 0 ≤ across red blue (f k) (f (k+s))
    cases f k <;> cases f (k+s) <;> decide
  have d := distances (of_pair h) hs
  simp only [lab,weight,sum_add_distrib,← mul_sum] at d
  change 8*count f s red blue + 16*count f s red gold + 15*count f s blue gold = 334 at d
  obtain ⟨u,hu,ea⟩ := degree f s red blue gold (by intro x y;cases x <;> cases y <;> decide)
  obtain ⟨v,hv,eb⟩ := degree f s blue red gold (by intro x y;cases x <;> cases y <;> decide)
  have swap : count f s blue red = count f s red blue := by
    apply sum_congr rfl
    intro k _
    cases f k <;> cases f (k+s) <;> decide
  rw [swap] at eb
  have z := nonneg f s blue gold
  rw [sa] at ea
  rw [sb] at eb
  exact crossing_arithmetic pos z hu hv ea eb d
end
end Legendre.Trip.Span
