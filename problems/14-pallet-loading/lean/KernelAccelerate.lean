import KernelGap

/-! The accelerated mediant search. One step takes a full Euclidean
run unless the denominator cap is met first. Every nonterminal step
reduces the sum of the two positive residuals by a factor at most 2/3. -/

namespace PalletLoading.Waste.Gap
open Farey

variable {N A a b : ℤ} {z : Gap}

abbrev Good (N A a : ℤ) (z : Gap) := Window N A a z.l z.q z.h z.r

def left (z : Gap) (A a : ℤ) := A*z.q-a*z.l
def right (z : Gap) (A a : ℤ) := a*z.h-A*z.r
def weight (z : Gap) (A a : ℤ) := z.left A a+z.right A a

def mirror (z : Gap) : Gap := ⟨-z.h,z.r,-z.l,z.q⟩

def run (N A a : ℤ) (z : Gap) :=
  min ((z.left A a-1)/z.right A a) ((N-z.q)/z.r)

def grow (N A a : ℤ) (z : Gap) : Gap :=
  let k := run N A a z
  ⟨z.l+k*z.h,z.q+k*z.r,z.h,z.r⟩

def step (N A a : ℤ) (z : Gap) : Gap :=
  if z.right A a < z.left A a then grow N A a z
  else (grow N (-A) a z.mirror).mirror

def search (N A a : ℤ) : ℕ → Gap → Gap
  | 0, z => z
  | f+1, z => if N<z.q+z.r then z else search N A a f (step N A a z)

private theorem reflected (h : Good N A a z) : Good N (-A) a z.mirror := by
  obtain ⟨u,v,w,x,det,lo,hi⟩ := h
  unfold Good mirror
  dsimp only
  refine ⟨v,u,x,w,?_,?_,?_⟩ <;> linarith only [det,lo,hi]

private theorem left_mirror (z : Gap) (A a : ℤ) :
    z.mirror.left (-A) a=z.right A a := by unfold mirror left right; dsimp; ring

private theorem right_mirror (z : Gap) (A a : ℤ) :
    z.mirror.right (-A) a=z.left A a := by unfold mirror left right; dsimp; ring

private theorem weight_mirror (z : Gap) (A a : ℤ) :
    z.mirror.weight (-A) a=z.weight A a := by
  rw [weight,weight,left_mirror,right_mirror,add_comm]

private theorem accelerated (h : Good N A a z) (room : z.q+z.r≤N)
    (order : z.right A a < z.left A a) :
    let t := grow N A a z
    Good N A a t ∧ (N<t.q+t.r ∨ 3*t.weight A a ≤ 2*z.weight A a) := by
  let x := z.left A a
  let y := z.right A a
  let k := run N A a z
  have hx : 0<x := sub_pos.mpr h.left
  have hy : 0<y := sub_pos.mpr h.right
  have hr := h.rpos
  have hq := h.qpos
  have ord : y<x := order
  have kp : 1≤k := le_min
    ((Int.le_ediv_iff_mul_le hy).mpr (by rw [one_mul]; omega))
    ((Int.le_ediv_iff_mul_le hr).mpr (by rw [one_mul]; omega))
  have ku : k*y≤x-1 := (Int.le_ediv_iff_mul_le hy).mp (min_le_left _ _)
  have kv : k*z.r≤N-z.q := (Int.le_ediv_iff_mul_le hr).mp (min_le_right _ _)
  have step := mul_le_mul_of_nonneg_right kp hy.le
  have move := mul_le_mul_of_nonneg_right kp hr.le
  rw [one_mul] at step move
  have gain : (grow N A a z).left A a=x-k*y := by
    change A*(z.q+k*z.r)-a*(z.l+k*z.h)=_
    unfold x y left right
    ring
  refine ⟨?_,?_⟩
  · change Window N A a (z.l+k*z.h) (z.q+k*z.r) z.h z.r
    refine ⟨by omega,hr,by omega,h.rbound,?_,?_,h.right⟩
    · linarith only [h.det]
    · change A*(z.q+k*z.r)-a*(z.l+k*z.h)=_ at gain
      omega
  · change N<z.q+k*z.r+z.r ∨ 3*((grow N A a z).left A a+y)≤2*(x+y)
    rw [gain]
    rcases lt_or_ge N (z.q+k*z.r+z.r) with stop|cont
    · exact Or.inl stop
    have ok : k+1≤(N-z.q)/z.r := (Int.le_ediv_iff_mul_le hr).mpr (by
      rw [add_mul,one_mul]; omega)
    have sat : (x-1)/y<k+1 := by
      have e : k=min ((x-1)/y) ((N-z.q)/z.r) := rfl
      omega
    have top := (Int.ediv_lt_iff_lt_mul hy).mp sat
    rw [add_mul,one_mul] at top
    omega

private theorem progress (h : Good N A a z) (room : z.q+z.r≤N)
    (large : N<a) {B : ℤ} (det : A*b-B*a=1) :
    let t := step N A a z
    Good N A a t ∧ (N<t.q+t.r ∨ 3*t.weight A a≤2*z.weight A a) := by
  have neq : z.right A a≠z.left A a := by
    intro tie
    have x : A*(z.q+z.r)=a*(z.l+z.h) := by unfold left right at tie; linarith only [tie]
    have q := h.qpos
    have r := h.rpos
    have pos : 0<a := by omega
    have e : z.q+z.r=a*((z.l+z.h)*b-B*(z.q+z.r)) := by
      have y := congrArg (fun i => i*(z.q+z.r)) det
      have w := congrArg (fun i => i*b) x
      dsimp only at y w
      linarith only [y,w]
    have f : 1≤(z.l+z.h)*b-B*(z.q+z.r) :=
      pos_of_mul_pos_right (by rw [← e]; omega) pos.le
    have g := mul_le_mul_of_nonneg_left f pos.le
    rw [mul_one] at g
    omega
  unfold step
  split
  · rename_i yes
    exact accelerated h room yes
  · rename_i no
    have lt : z.mirror.right (-A) a<z.mirror.left (-A) a :=
      by rw [right_mirror,left_mirror]; omega
    obtain ⟨good,drop⟩ := accelerated (reflected h) (by
      change z.r+z.q≤N; omega) lt
    let s := grow N (-A) a z.mirror
    have back : Good N A a s.mirror := by simpa only [neg_neg] using reflected good
    refine ⟨back,?_⟩
    rcases drop with done|smaller
    · left
      change N<s.r+s.q
      change N<s.q+s.r at done
      omega
    · right
      have eq : s.mirror.weight A a=s.weight (-A) a := by
        simpa only [neg_neg] using weight_mirror s (-A) a
      rw [weight_mirror] at smaller
      change 3*s.mirror.weight A a≤2*z.weight A a
      rw [eq]
      exact smaller

private theorem reaches {f : ℕ} {B : ℤ} (large : N<a) (det : A*b-B*a=1)
    (h : Good N A a z)
    (room : N<z.q+z.r ∨ 2^f*z.weight A a < (3:ℤ)^f) :
    let u := search N A a f z
    Good N A a u ∧ N<u.q+u.r := by
  induction f generalizing z with
  | zero =>
    have x : 0<z.left A a := sub_pos.mpr h.left
    have y : 0<z.right A a := sub_pos.mpr h.right
    simp only [pow_zero,one_mul,weight] at room
    exact ⟨h,by rw [search]; omega⟩
  | succ f ih =>
    rw [search]
    split
    · rename_i done
      exact ⟨h,done⟩
    · rename_i notyet
      obtain ⟨g,d⟩ := progress h (le_of_not_gt notyet) large det
      apply ih g
      rcases d with done|smaller
      · exact Or.inl done
      right
      have lim := room.resolve_left notyet
      rw [pow_succ,pow_succ] at lim
      have e := mul_le_mul_of_nonneg_left smaller (show (0:ℤ)≤2^f by
        exact pow_nonneg (by decide) _)
      linarith only [e,lim]

def find (K a b : ℕ) : Gap :=
  if a≤2*K then ⟨0,0,0,0⟩
  else search (2*K) (inv a b) a (2*(a.log2+1)) ⟨0,1,1,1⟩

private theorem fuel (a : ℕ) (ha : 0<a) :
    2^(2*(a.log2+1))*(a:ℤ) < (3:ℤ)^(2*(a.log2+1)) := by
  let k := a.log2+1
  have bounded : a<2^k := (Nat.log2_lt ha.ne').mp (Nat.lt_succ_self _)
  have h : (a:ℤ)<2^k := by exact_mod_cast bounded
  calc
    _ < (2:ℤ)^(2*k)*2^k := mul_lt_mul_of_pos_left h (pow_pos (by decide) _)
    _ = (8:ℤ)^k := by rw [pow_mul,← mul_pow]; rfl
    _ ≤ (9:ℤ)^k := pow_le_pow_left₀ (by decide) (by decide) _
    _ = (3:ℤ)^(2*k) := by rw [pow_mul]; rfl

theorem find_valid {K a b : ℕ} (hk : 0<K) (cop : a.Coprime b) :
    (find K a b).Valid K a b := by
  rw [find]
  split
  · unfold Valid; dsimp; omega
  rename_i big
  have ha : 0<(a:ℤ) := by omega
  have det := inverse cop
  have pos : 0<inv a b := by
    have nonneg := Int.emod_nonneg (a.gcdB b) ha.ne'
    change 0≤inv a b at nonneg
    by_contra bad
    rw [show inv a b=0 by omega,zero_mul] at det
    have ef : (a:ℤ)*(-partner a b)=1 := by linarith only [det]
    have p : 1≤ -partner a b := pos_of_mul_pos_right (by rw [ef]; decide) ha.le
    have u := mul_le_mul_of_nonneg_left p ha.le
    rw [mul_one] at u
    omega
  have top : inv a b<a := Int.emod_lt_of_pos _ ha
  have initial : Good (2*(K:ℤ)) (inv a b) a ⟨0,1,1,1⟩ := by
    refine ⟨by decide,by decide,by dsimp; omega,by dsimp; omega,by decide,?_,?_⟩
    · simpa using pos
    · simpa using top
  have start : (Gap.mk 0 1 1 1).weight (inv a b) a=(a:ℤ) := by
    unfold weight left right
    dsimp
    ring
  obtain ⟨win,stop⟩ := reaches (f:=2*(a.log2+1)) (by omega) det initial
    (Or.inr (by rw [start]; exact fuel a (by omega)))
  let z := search (2*(K:ℤ)) (inv a b) a (2*(a.log2+1)) ⟨0,1,1,1⟩
  change Good (2*(K:ℤ)) (inv a b) a z at win
  change z.Valid K a b
  obtain ⟨qp,rp,qb,rb,id,lo,hi⟩ := win
  have hp : 0<z.h := pos_of_mul_pos_right ((mul_pos pos rp).trans hi) ha.le
  have low : 0≤z.l := by
    by_contra bad
    have x := mul_le_mul_of_nonneg_right (show z.l≤ -1 by omega) rp.le
    have y := mul_pos hp qp
    rw [neg_one_mul] at x
    omega
  have lt := lt_of_mul_lt_mul_left (lo.trans (mul_lt_mul_of_pos_right top qp)) ha.le
  have high : z.h≤z.r := by
    by_contra bad
    have x := mul_le_mul_of_nonneg_right (show z.r+1≤z.h by omega) qp.le
    have y := mul_le_mul_of_nonneg_right (show z.l+1≤z.q by omega) rp.le
    rw [add_mul,one_mul] at x y
    linarith only [x,y,id,qp,rp]
  exact ⟨low,by omega,qp.le,qb,hp.le,by omega,rp.le,rb,Or.inr ⟨qp,rp,id,lo,hi,stop⟩⟩

#print axioms find_valid
end PalletLoading.Waste.Gap
