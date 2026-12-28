import StackRounding

/-! Upward rounding at the intersection of two prefixes. -/
namespace PalletLoading.Staggered.Stacks.Meet
open Rounding

variable {a b h d v w p r D U z s : ℤ}

def up (a h p G : ℤ) := -down a h 1 (-p) (-G)
def extra (a b d h p G : ℤ) := -stock a b d h 1 (-p) (-G)

theorem scale_up (inv : h*b=d*a+1) (p G : ℤ) :
    h*extra a b d h p G=d*up a h p G-G := by
  have e := scale inv 1 (-p) (-G)
  unfold up extra
  rw [mul_neg,mul_neg]
  omega

theorem bounds_up (hp : 0<h) (a p D : ℤ) :
    p ≤ up a h p D ∧ up a h p D < p+h := by
  have e := bounds hp (show (0:ℤ)<1 by decide) a (-p) (-D)
  simp only [one_mul,mul_one] at e
  unfold up
  omega

theorem exact_up (hp : 0<h) (inv : h*b=d*a+1) (pt : d*p-D=h*z) :
    up a h p D=p ∧ extra a b d h p D=z := by
  have eq : d*(-p)-(-D)=h*(-z) := by rw [mul_neg,mul_neg];omega
  have y : up a h p D=p := by
    unfold up
    rw [precise hp (show (0:ℤ)<1 by decide) inv (by exact (one_mul (-p)).symm) eq,neg_neg]
  refine ⟨y,?_⟩
  apply mul_left_cancel₀ hp.ne'
  rw [scale_up inv,y,pt]

theorem next_up (hp : 0<h) (inv : h*b=d*a+1) (pt : d*r-U=h*s) (le : p≤r) :
    up a h p U≤r := by
  let k := divDown a h 1 (-r) (-U)-divDown a h 1 (-p) (-U)
  have diff : up a h p U-r=h*k := by
    have e := (exact_up hp inv pt).1
    unfold k
    unfold up down at e ⊢
    rw [mul_sub]
    omega
  have := bounds_up hp a p U
  by_contra! bad
  by_cases sn : k≤0
  · have := mul_nonpos_of_nonneg_of_nonpos hp.le sn
    omega
  have := mul_le_mul_of_nonneg_left (show 1≤k by omega) hp.le
  rw [mul_one] at this
  omega

theorem compare_up (hp : 0<h) (dp : 0<d) (inv : h*b=d*a+1)
    (col : d*p-D=h*z) (row : d*r-U=h*s)
    (le : p≤r) (lr : z≤s) (diff : D<U+d) :
    let F := up a h (min p r) (min D U)
    let T := extra a b d h (min p r) (min D U)
    p≤F ∧ F<p+h ∧ F≤r ∧ z≤T ∧ T<z+d ∧ T≤s ∧
      (D≤U → F=p ∧ T=z) := by
  rw [min_eq_left le]
  by_cases small : D≤U
  · rw [min_eq_left small]
    obtain ⟨f,g⟩ := exact_up hp inv col
    dsimp only
    rw [f,g]
    omega
  rw [min_eq_right (show U≤D by omega)]
  let F := up a h p U
  let T := extra a b d h p U
  have eq : h*T=d*F-U := scale_up inv _ _
  obtain ⟨lo,hi⟩ := bounds_up hp a p U
  have top := next_up hp inv row le
  have loD := mul_le_mul_of_nonneg_left lo dp.le
  have capD := mul_le_mul_of_nonneg_left top dp.le
  have hiD := mul_le_mul_of_nonneg_left (show F+1≤p+h by omega) dp.le
  rw [mul_add,mul_add,mul_one,mul_comm d h] at hiD
  dsimp only [T,F] at eq hiD
  refine ⟨lo,hi,top,?_,?_,?_,by omega⟩
  · apply le_of_mul_le_mul_left _ hp
    omega
  · apply lt_of_mul_lt_mul_left _ hp.le
    rw [mul_add]
    omega
  · apply le_of_mul_le_mul_left _ hp
    omega

theorem min_growth (uw : v≤w) (lr : p≤r) : min v r-min v p≤min w r-min w p := by omega

theorem step_growth {i j k l : ℤ} (pp : p≤r) (ik : i≤k) (ij : j-i=l-k) (rise : i≤j) :
    min l p - min k p ≤ min j r - min i r := by omega

#print axioms compare_up
end PalletLoading.Staggered.Stacks.Meet

/-! The case of one period in each terminal count. Only the two
positions at the moving boundary can have a correction. -/
namespace PalletLoading.Staggered.Stacks.Meet

def mid (x n i : ℕ) := i*n/x

theorem mid_mono (x n : ℕ) {i l : ℕ} (il : i≤l) : mid x n i≤mid x n l :=
  Nat.div_le_div_right (Nat.mul_le_mul_right n il)

structure Prefix (a b h d x t n K : ℕ) (R C : ℤ) (P D U S : ℕ → ℤ) : Prop where
  inv : h*b=d*a+1
  ap : 0<a
  bp : 0<b
  hd : 0<h ∧ h<d
  xp : 0<x
  np : 0<n
  kp : 0<K
  room : h*n≤a
  cpos : 0<C
  rpos : 0<R
  tc : (t:ℤ)=h*(n:ℤ)+R
  bc : (b:ℤ)=d*(x:ℤ)+C
  p0 : P 0=0
  pn : P n=x*R
  d0 : D 0=0
  u0 : U 0=0
  ux : U x=D n
  s0 : S 0=0
  pMono : ∀ j, j<n → P j≤P (j+1)
  dMono : ∀ j, j<n → D j≤D (j+1)
  uMono : ∀ i l, i≤l → l≤x → U i≤U l
  col : ∀ j, j≤n → d*P j-D j=h*((j:ℤ)*C)
  row : ∀ i, i≤x → d*((i:ℤ)*R)-U i=h*S i
  early : ∀ i, i≤x → ∀ j, j≤n → j≤mid x n i →
    P j≤i*R ∧ (j:ℤ)*C≤S i ∧ D j<U i+d ∧ (j<mid x n i → D j≤U i)
  late : ∀ i, i≤x → ∀ j, j≤n → mid x n i<j →
    (i:ℤ)*R≤P j ∧ S i≤j*C ∧ U i<D j+d ∧ (mid x n i+1<j → U i≤D j)

def core (P : ℕ → ℤ) (R : ℤ) (i j : ℕ) := min (P j) (i*R)
def G (D U : ℕ → ℤ) (i j : ℕ) := min (D j) (U i)
def phi (a h : ℕ) (R : ℤ) (P D U : ℕ → ℤ) (i j : ℕ) :=
  up a h (core P R i j) (G D U i j)
def psi (a b d h : ℕ) (R : ℤ) (P D U : ℕ → ℤ) (i j : ℕ) :=
  extra a b d h (core P R i j) (G D U i j)
def full (h : ℕ) (F : ℕ → ℕ → ℤ) (i j : ℕ) := (h:ℤ)*i*j+F i j

variable {a b h d x t n K i l j : ℕ} {R C : ℤ} {P D U S : ℕ → ℤ}
variable (p : Prefix a b h d x t n K R C P D U S)
include p

theorem Prefix.left (hi : i≤x) (hj : j≤n) (small : j≤mid x n i) :
    let Y := phi a h R P D U i j
    let V := psi a b d h R P D U i j
    P j≤Y ∧ Y<P j+h ∧ Y≤i*R ∧ (j:ℤ)*C≤V ∧ V<j*C+d ∧ V≤S i ∧
      (D j≤U i → Y=P j ∧ V=j*C) := by
  obtain ⟨u,v,w,_⟩ := p.early _ hi _ hj small
  have hpos := p.hd
  exact compare_up (a:=(a:ℤ)) (b:=(b:ℤ)) (by omega) (by omega) (by exact_mod_cast p.inv) (p.col _ hj) (p.row _ hi) u v w

theorem Prefix.right (hi : i≤x) (hj : j≤n) (big : mid x n i<j) :
    let Y := phi a h R P D U i j
    let V := psi a b d h R P D U i j
    i*R≤Y ∧ Y<i*R+h ∧ Y≤P j ∧ S i≤V ∧ V<S i+d ∧ V≤j*C ∧
      (U i≤D j → Y=i*R ∧ V=S i) := by
  obtain ⟨u,v,w,_⟩ := p.late _ hi _ hj big
  have hpos := p.hd
  dsimp only [phi,psi,G,core]
  rw [min_comm (P j),min_comm (D j)]
  exact compare_up (a:=(a:ℤ)) (b:=(b:ℤ)) (by omega) (by omega) (by exact_mod_cast p.inv) (p.row _ hi) (p.col _ hj) u v w

theorem Prefix.exception (hi : i≤x) (hj : j≤n)
    (nz : phi a h R P D U i j≠core P R i j) :
    (j=mid x n i ∧ U i<D j) ∨ (j=mid x n i+1 ∧ D j<U i) := by
  rcases le_or_gt j (mid x n i) with sm|bg
  · obtain ⟨a1,_,_,a4⟩ := p.early _ hi _ hj sm
    have diff : U i<D j := by
      apply lt_of_not_ge
      intro neg
      apply nz
      exact ((p.left hi hj sm).2.2.2.2.2.2 neg).1.trans (min_eq_left a1).symm
    exact Or.inl ⟨le_antisymm sm (le_of_not_gt (fun z => not_le_of_gt diff (a4 z))),diff⟩
  obtain ⟨a1,_,_,a4⟩ := p.late _ hi _ hj bg
  have diff : D j<U i := by
    apply lt_of_not_ge
    intro neg
    apply nz
    exact ((p.right hi hj bg).2.2.2.2.2.2 neg).1.trans (min_eq_right a1).symm
  exact Or.inr ⟨le_antisymm (le_of_not_gt (fun z => not_le_of_gt diff (a4 z))) bg,diff⟩

theorem Prefix.order (hi : i≤l) (hl : l≤x) (hj : j<n) :
    phi a h R P D U i (j+1)=core P R i (j+1) ∨
      phi a h R P D U l j=core P R l j := by
  have im := mid_mono x n hi
  have us := p.uMono i l hi hl
  have ds := p.dMono j hj
  by_contra! bad
  have e1 := p.exception (hi.trans hl) (show j+1≤n from hj) bad.1
  have e2 := p.exception hl hj.le bad.2
  omega

theorem Prefix.diffs (hi : i≤x) (hj : j<n) :
    let v := edgeStep (psi a b d h R P D U) i j
    (-(d:ℤ))<v ∧ v<C+d ∧ (j<mid x n i → C≤v) ∧ (mid x n i<j → v≤0) := by
  have delta : ((j+1:ℕ):ℤ)*C=(j:ℤ)*C+C := by push_cast;ring
  have cp := p.cpos
  have hp := p.hd
  dsimp only [edgeStep]
  rcases lt_trichotomy j (mid x n i) with lo|eq|hi'
  · have q := p.left hi (show j+1≤n from hj) lo
    have q' := ((p.left hi hj.le lo.le).2.2.2.2.2.2
      ((p.early i hi j hj.le lo.le).2.2.2 lo)).2
    dsimp only at q
    omega
  · have q := p.left hi hj.le eq.le
    have q' := p.right hi (show j+1≤n from hj) (by omega)
    dsimp only at q q'
    omega
  · have q := p.right hi hj.le hi'
    have q' := ((p.right hi (show j+1≤n from hj) (by omega)).2.2.2.2.2.2
      ((p.late i hi (j+1) hj (by omega)).2.2.2 (by omega))).2
    dsimp only at q
    omega

#print axioms Prefix.order
#print axioms Prefix.diffs
end PalletLoading.Staggered.Stacks.Meet

/-! The corrections preserve both shifts between consecutive layers. -/
namespace PalletLoading.Staggered.Stacks.Meet
open Finset

variable {a b h d x t n K i l j : ℕ} {R C : ℤ} {P D U S : ℕ → ℤ}

theorem full_row (h : ℕ) (F : ℕ → ℕ → ℤ) (i j : ℕ) :
    rowStep (full h F) i j=(h:ℤ)*j+rowStep F i j := by
  dsimp only [rowStep,full]
  push_cast
  ring

theorem full_edge (h : ℕ) (T : ℕ → ℕ → ℤ) (i j : ℕ) :
    edgeStep (full h T) i j=(h:ℤ)*i+edgeStep T i j := by
  dsimp only [edgeStep,full]
  push_cast
  ring

variable (p : Prefix a b h d x t n K R C P D U S)
include p

theorem Prefix.rise (il : i≤l) (hl : l<x) (hj : j<n) :
    rowStep (full h (phi a h R P D U)) l j ≤ rowStep (full h (phi a h R P D U)) i (j+1) := by
  have hp : (0:ℤ)<h := by exact_mod_cast p.hd.1
  have lower (u v : ℕ) :
      core P R u v ≤ phi a h R P D U u v ∧ phi a h R P D U u v < core P R u v+h :=
    bounds_up hp _ _ _
  have il' : (i:ℤ)*R≤(l:ℤ)*R :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast il) p.rpos.le
  have eq : ((i+1:ℕ):ℤ)*R-i*R=((l+1:ℕ):ℤ)*R-l*R := by push_cast;ring
  have lo : (i:ℤ)*R≤((i+1:ℕ):ℤ)*R := by
    push_cast
    rw [add_mul,one_mul]
    exact le_add_of_nonneg_right p.rpos.le
  have lead : core P R (l+1) j-core P R l j ≤ core P R (i+1) (j+1)-core P R i (j+1) := by
    unfold core
    simp only [min_comm (P j),min_comm (P (j+1))]
    exact step_growth (p.pMono _ hj) il' eq lo
  have eps := p.order (show i≤l+1 by omega) (show l+1≤x from hl) hj
  have z1 := lower i (j+1)
  have z2 := lower (l+1) j
  have z3 := lower l j
  have z4 := lower (i+1) (j+1)
  rw [full_row,full_row, Nat.cast_add,Nat.cast_one,mul_add,mul_one]
  unfold rowStep
  rcases eps with eq|eq <;> omega

theorem Prefix.shift (hi : i<x) (hj : j+1<n) :
    edgeStep (full d (psi a b d h R P D U)) i (j+1) ≤
      edgeStep (full d (psi a b d h R P D U)) (i+1) j := by
  have e1 := p.diffs (show i+1≤x from hi) (show j<n by omega)
  have e2 := p.diffs hi.le hj
  have le := mid_mono x n (show i≤i+1 by omega)
  dsimp only at e1 e2
  rw [full_edge,full_edge,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
  by_cases small : j<mid x n (i+1)
  · have := e1.2.2.1 small
    omega
  have := e2.2.2.2 (by omega)
  omega

theorem Prefix.build :
    Potential a b h d x t n K n (fun _ => 1)
      (full h (phi a h R P D U)) (G D U) (full d (psi a b d h R P D U)) := by
  have inv : (h:ℤ)*b=d*(a:ℤ)+1 := by exact_mod_cast p.inv
  have hp : (0:ℤ)<h := by exact_mod_cast p.hd.1
  have bot (i : ℕ) (hi : i≤x) : 0≤U i ∧ U i≤D n := by
    have lo := p.uMono 0 i (by omega) hi
    have top := p.uMono i x hi le_rfl
    rw [p.u0] at lo
    rw [p.ux] at top
    exact ⟨lo,top⟩
  have lim (j : ℕ) (hj : j≤n) : 0≤D j ∧ D j≤D n := by
    have := betweenEnds p.dMono hj
    rwa [p.d0] at this
  have pos (j : ℕ) (hj : j≤n) : 0≤P j ∧ P j≤x*R := by
    have := betweenEnds p.pMono hj
    rwa [p.p0,p.pn] at this
  have z (i : ℕ) (hi : i≤x) : 0≤(i:ℤ)*R ∧ (i:ℤ)*R≤x*R :=
    ⟨mul_nonneg (by omega) p.rpos.le,mul_le_mul_of_nonneg_right (by omega) p.rpos.le⟩
  refine ⟨p.inv,p.ap,p.bp,p.hd.1,p.xp,p.np,p.room,fun _ _ => p.kp,
    fun _ _ => le_rfl,by simp [total],?_,?_,?_,?_,?_,?_,
    fun _ hi _ hj => p.rise le_rfl hi hj,
    fun i hi _ hj => p.rise (Nat.le_succ i) hi hj,
    fun i hi _ hj => p.shift (by omega : i<x) hj⟩
  · intro i hi
    simp [full,phi,core,G,p.p0,p.d0,min_eq_left (z i hi).1,
      min_eq_left (bot i hi).1,up,Rounding.down,Rounding.divDown]
  · intro i hi
    have exactR := (exact_up hp inv (p.row _ hi)).1
    unfold full phi core G
    rw [p.pn,min_eq_right (z i hi).2,min_eq_right (bot i hi).2,exactR,p.tc]
    ring
  · intro i _ j _
    have relation := scale_up inv (core P R i j) (G D U i j)
    unfold full phi psi
    rw [mul_add,mul_add,relation]
    ring
  · intro i hi j hj
    unfold edgeStep G
    simp only [min_comm (D j),min_comm (D (j+1))]
    exact min_growth (p.uMono i (i+1) (Nat.le_succ _) hi) (p.dMono _ hj)
  · intro j hj
    simp [full,psi,core,G,p.u0,min_eq_right (pos j hj).1,min_eq_right (lim j hj).1,
      extra,Rounding.stock,Rounding.divDown]
  · intro j hj
    have exactC := (exact_up hp inv (p.col _ hj)).2
    unfold full psi core G
    rw [p.ux,min_eq_left (pos j hj).2,min_eq_left (lim j hj).2,exactC,p.bc]
    simp only [total,sum_const,card_range,smul_eq_mul,mul_one]
    ring

#print axioms Prefix.build
end PalletLoading.Staggered.Stacks.Meet
