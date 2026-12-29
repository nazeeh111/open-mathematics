import SampleReal

/-!
At the first integer wall above the initial value P, choose the steepest
active fitting sum. Its intercept is at most P/2. This elementary
property lets a pair of integer table entries choose an axis.
-/

namespace PalletLoading.Support.Sampling
open Finset

variable {W H u v P Q k l p q i j h r c e : ℕ} {z w t : ℝ}

def Supports (W u v : ℕ) (z X : ℝ) : Prop :=
  ∀ i j : ℕ, i*u+j*v≤W → (i:ℝ)+j*z ≤ X

theorem Supports.floor (s : Supports W u v z ((p:ℝ)+t)) (ht : t<1) :
    W/u≤p := by
  have g := s (W/u) 0 (by simpa using Nat.div_mul_le_self W u)
  have f : ((W/u:ℕ):ℝ)<(p:ℝ)+1 := by simp only [Nat.cast_zero,zero_mul,add_zero] at g; linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast f)

theorem zero_support (hu : 0<u) :
    Supports W u v 0 ((W/u:ℕ):ℝ) := by
  intro i j f
  rw [mul_zero,add_zero]
  exact_mod_cast (Nat.le_div_iff_mul_le hu).mpr (by omega : i*u≤W)

/-- At ratio z the wall equals P+1 and the fitting pair (i,j)
is active. The last property is obtained by resolving ties. -/
structure Crossing (W u v i j : ℕ) (z : ℝ) : Prop where
  positive : 0<z
  slope : 0<j
  fits : i*u+j*v≤W
  upper : Supports W u v z (((W/u:ℕ):ℝ)+1)
  active : (i:ℝ)+j*z=((W/u:ℕ):ℝ)+1
  half : 2*i≤W/u

/-- Both walls need only fit one side of length v. No enumeration
of all values attained by the wall function is needed. -/
theorem exists_crossing (hu : 0<u) (hv : 0<v) (fit : v≤W) :
    ∃ i j z, Crossing W u v i j z := by
  classical
  let P := W/u
  let L := (range (P+1) ×ˢ range (W/v+1)).filter
    (fun a : ℕ×ℕ => 0<a.2 ∧ a.1*u+a.2*v≤W)
  have mem (i j : ℕ) : (i,j) ∈ L ↔ 0<j ∧ i*u+j*v≤W := by
    simp only [L,mem_filter,mem_product,mem_range]
    refine ⟨fun g => g.2,fun g => ⟨⟨?_,?_⟩,g⟩⟩
    · exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hu).mpr (by omega))
    · exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hv).mpr (by omega))
  have non : L.Nonempty := ⟨(0,1),(mem 0 1).mpr ⟨by decide,by simpa using fit⟩⟩
  let ratio (a : ℕ×ℕ) : ℝ := ((P:ℝ)+1-a.1)/a.2
  obtain ⟨a,ha,minimal⟩ := exists_min_image L ratio non
  let z := ratio a
  let active := L.filter (fun b => z=ratio b)
  have ane : active.Nonempty := ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨⟨i,j⟩,hi,maximal⟩ := exists_max_image active Prod.snd ane
  obtain ⟨pair,tie⟩ := mem_filter.mp hi
  obtain ⟨jp,old⟩ := (mem i j).mp pair
  have jr : (0:ℝ)<j := by exact_mod_cast jp
  have le : i≤P := (Nat.le_div_iff_mul_le hu).mpr (by omega)
  have ir : (i:ℝ)≤P := by exact_mod_cast le
  have zp : 0<z := by
    rw [tie]
    exact div_pos (by dsimp only; linarith) jr
  have eq : (i:ℝ)+j*z=(P:ℝ)+1 := by
    have g := (eq_div_iff jr.ne').mp (show z=((P:ℝ)+1-i)/j from tie)
    linarith
  refine ⟨i,j,z,zp,jp,old,?_,eq,?_⟩
  · intro x y g
    change (x:ℝ)+y*z ≤ (P:ℝ)+1
    by_cases e : y=0
    · have lx : x≤P := (Nat.le_div_iff_mul_le hu).mpr (by omega)
      have rx : (x:ℝ)≤P := by exact_mod_cast lx
      rw [e,Nat.cast_zero,zero_mul,add_zero]
      linarith
    · have yp : 0<y := by omega
      have best : z≤((P:ℝ)+1-x)/y := minimal _ ((mem x y).mpr ⟨yp,g⟩)
      have := (le_div_iff₀ (by exact_mod_cast yp : (0:ℝ)<y)).mp best
      linarith
  · change 2*i≤P
    by_contra bad
    let b := 2*i-(P+1)
    have bal : b+(P+1)=2*i := Nat.sub_add_cancel (Nat.lt_of_not_ge bad)
    have next : W<(P+1)*u := (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self P)
    have room : b*u+(2*j)*v≤W := by
      have f := congrArg (fun k => k*u) bal
      dsimp only at f
      rw [add_mul,mul_assoc 2] at f
      rw [mul_assoc]
      omega
    have tied : z=ratio (b,2*j) := by
      have r : (b:ℝ)+(P+1:ℝ)=2*i := by exact_mod_cast bal
      have jp' : (0:ℝ)<((2*j:ℕ):ℝ) := by exact_mod_cast (show 0<2*j by omega)
      change z=((P:ℝ)+1-(b:ℝ))/((2*j:ℕ):ℝ)
      rw [eq_div_iff jp'.ne']
      push_cast
      linarith only [r,eq]
    have no : 2*j≤j := maximal (b,2*j)
      (mem_filter.mpr ⟨(mem b (2*j)).mpr ⟨by omega,room⟩,tied⟩)
    omega

/-- An admissible height at p columns must leave room for the demand
on the opposite axis at every ratio. -/
def Upper (H u v l p c : ℕ) : Prop :=
  ∀ (w : ℝ) (q : ℕ) (t : ℝ), 0≤w → 0≤t → t<1 →
    Supports H u v w ((q:ℝ)+t) → (c:ℝ)+l*w ≤ p*((q:ℝ)+t)

/-- Two integers c and e on the first interval. The opposite wall
ranges over its entire domain. -/
structure First (W H u v k l c e : ℕ) : Prop where
  left : Upper H u v l (W/u) c
  right : Upper H u v l (W/u+1) e
  along : ∀ z t : ℝ, 0≤z → 0≤t → t≤1 →
    Supports W u v z (((W/u:ℕ):ℝ)+t) → k*z ≤ (1-t)*c+t*e

theorem Upper.zero (g : Upper H u v l p c) (hu : 0<u) :
    c≤p*(H/u) := by
  have e := g 0 (H/u) 0 le_rfl le_rfl zero_lt_one (by
    rw [add_zero]
    exact zero_support hu)
  rw [mul_zero,add_zero,add_zero] at e
  exact_mod_cast e

theorem Upper.step (g : Upper H u v l p c) : Upper H u v l (p+1) (c+H/u) := by
  intro w q t hw ht lt h
  have lo : ((H/u:ℕ):ℝ)≤q := by exact_mod_cast h.floor lt
  have f := g w q t hw ht lt h
  push_cast
  linarith

theorem First.raise (f : First W H u v k l c e) :
    First W H u v k l c (max e (c+H/u)) := by
  refine ⟨f.left,?_,?_⟩
  · rcases le_total e (c+H/u) with h|h
    · rw [max_eq_right h]
      exact f.left.step
    · rw [max_eq_left h]
      exact f.right
  · intro z t hz ht ht' wall
    exact (f.along z t hz ht ht' wall).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (by exact_mod_cast le_max_left e (c+H/u)) ht))

theorem RealTable.turn (h : RealTable W H u v k l) : RealTable H W u v l k := by
  obtain ⟨C,D,b,x,y⟩ := h
  refine ⟨D,C,?_,y,x⟩
  intro p q hp hq
  rw [add_comm,mul_comm]
  exact b q p hq hp

/-- Every table gives the two admissible entries on either axis. -/
theorem RealTable.first (h : RealTable W H u v k l) :
    ∃ c e, First W H u v k l c e := by
  obtain ⟨C,D,b,x,y⟩ := h
  have up (p : ℕ) (hp : W/u≤p) : Upper H u v l p (C p) := by
    intro w q t hw ht lt wall
    have a := wall.floor lt
    have r : (C p:ℝ)+D q ≤ (p:ℝ)*q := by exact_mod_cast b p q hp a
    have s : (C p:ℝ)+D (q+1) ≤ (p:ℝ)*(q+1:ℝ) := by
      exact_mod_cast b p (q+1) hp (by omega)
    have g := y w q t hw ht lt wall
    linarith only [g,mul_le_mul_of_nonneg_left r (sub_nonneg.mpr lt.le),
      mul_le_mul_of_nonneg_left s ht]
  refine ⟨_,_,up (W/u) le_rfl,up (W/u+1) (Nat.le_succ _),?_⟩
  intro z t hz ht ht' wall
  rcases lt_or_eq_of_le ht' with lt|rfl
  · exact x z _ t hz ht lt wall
  · have e := x z (W/u+1) 0 hz le_rfl zero_lt_one (by
      rw [add_zero,Nat.cast_add,Nat.cast_one]
      exact wall)
    simpa using e

theorem First.endpoint (f : First W H u v k l c e) (X : Crossing W u v i j z) :
    k*z ≤ (e:ℝ) := by
  simpa using f.along z 1 X.positive.le zero_le_one le_rfl X.upper

private theorem strict (X : Crossing W u v i j z) (bad : Q*j<k) :
    ((Q*(W/u+1-i):ℕ):ℝ) < k*z := by
  have hj : ((Q*j:ℕ):ℝ)<k := by exact_mod_cast bad
  have g := mul_lt_mul_of_pos_right hj X.positive
  rw [Nat.cast_mul] at g
  have a := congrArg (fun t : ℝ => (Q:ℝ)*t) X.active
  dsimp only at a
  rw [Nat.cast_mul,Nat.cast_sub (show i≤W/u+1 by have := X.half; omega)]
  push_cast
  linarith only [g,a]

/-- Each strict slope excess costs a full integer at the endpoint.
The two costs cannot both fit the crossing inequality. -/
theorem First.choice (f : First W H u v k l c e)
    (X : Crossing W u v i j z) (Y : Crossing H u v h r w) :
    k≤H/u*j ∨ l≤W/u*r := by
  by_contra bad
  push_neg at bad
  have a : H/u*(W/u+1-i)<e := by exact_mod_cast (strict X bad.1).trans_le (f.endpoint X)
  have endY := f.right w (H/u+1) 0 Y.positive.le le_rfl zero_lt_one (by
    rw [add_zero,Nat.cast_add,Nat.cast_one]
    exact Y.upper)
  rw [add_zero] at endY
  have b : e+W/u*(H/u+1-h)<(W/u+1)*(H/u+1) := by
    exact_mod_cast (add_lt_add_left (strict Y bad.2) (e:ℝ)).trans_le endY
  have c₁ := Nat.mul_le_mul_left (H/u) X.half
  have c₂ := Nat.mul_le_mul_left (W/u) Y.half
  rw [Nat.mul_sub] at a b
  have hi := Nat.mul_le_mul_left (H/u) (show i≤W/u+1 by have := X.half; omega)
  have hh := Nat.mul_le_mul_left (W/u) (show h≤H/u+1 by have := Y.half; omega)
  have m : H/u*(W/u+1) < e + H/u*i := by omega
  have n : e+W/u*(H/u+1) < (W/u+1)*(H/u+1)+W/u*h := by omega
  linarith only [m,n,c₁,c₂]

#print axioms exists_crossing
#print axioms RealTable.first
#print axioms First.raise
#print axioms First.choice
end PalletLoading.Support.Sampling
