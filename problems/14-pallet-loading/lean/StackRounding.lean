import StackTables
import StackSupply

/-! Rounding one integer table to agree with a second one. We keep
signed values until the final projection to an interval. -/
namespace PalletLoading.Staggered.Stacks
namespace Rounding
variable {a b h d x G i y w u r s t f : ℤ}

def divDown (a h x y G : ℤ) := (y+a*x*G)/(h*x)
def down (a h x y G : ℤ) := h*divDown a h x y G-a*G
def stock (a b d h x y G : ℤ) := d*divDown a h x y G-b*G

theorem scale (inv : h*b=d*a+1) (x y G : ℤ) :
    h*stock a b d h x y G=d*down a h x y G-G := by
  unfold stock down
  have eq := congrArg (fun z => z*G) inv
  dsimp only at eq
  nlinarith only [eq]

theorem bounds (hp : 0<h) (xp : 0<x) (a y G : ℤ) :
    x*down a h x y G ≤ y ∧ y < x*down a h x y G + h*x := by
  have p := mul_pos hp xp
  have eq := Int.ediv_add_emod (y+a*x*G) (h*x)
  have lo := Int.emod_nonneg (y+a*x*G) p.ne'
  have hi := Int.emod_lt_of_pos (y+a*x*G) p
  unfold down divDown
  constructor <;> nlinarith only [eq,lo,hi]

theorem precise (hp : 0<h) (xp : 0<x) (inv : h*b=d*a+1)
    (raw : y=x*f) (fit : d*f-G=h*t) :
    down a h x y G=f := by
  have e : f+a*G=h*(b*f-a*t) := by
    have e1 := congrArg (fun z => z*f) inv
    have e2 := congrArg (fun z => z*a) fit
    dsimp only at e1 e2
    nlinarith only [e1,e2]
  have form : y+a*x*G=h*x*(b*f-a*t) := by
    calc
      _ = x*(f+a*G) := by rw [raw];ring
      _ = _ := by rw [e];ring
  unfold down divDown
  rw [form,Int.mul_ediv_cancel_left _ (mul_pos hp xp).ne']
  omega

theorem margin {A B C D m n p q : ℤ}
    (xp : 0<x) (low : A < x*m + h*x) (hi : x*n ≤ B)
    (low' : C < x*p + h*x) (hi' : x*q ≤ D)
    (room : 2*(h*x) ≤ A-B+C-D ∨ (h*x ≤ A-B+C-D ∧ A=x*m)) :
    n-p < m-q := by
  apply lt_of_mul_lt_mul_left _ xp.le
  rw [mul_sub,mul_sub]
  omega

theorem growing (uw : u≤w) (rs : r≤s) (l : ℤ) :
    max 0 (u+s-l) - max 0 (u+r-l) ≤
      max 0 (w+s-l) - max 0 (w+r-l) := by omega

theorem across {z : ℤ} (small : w≤d) (dp : 0≤d) (bound : s-r≤z-s+d) (rs : r≤s) (sz : s≤z)
    (u l : ℤ) :
    max 0 (u+w+s-l)-max 0 (u+w+r-l) -
      (max 0 (u+z-l)-max 0 (u+s-l)) ≤ d := by
  omega

theorem lift_delta {A B C D U V : ℤ}
    (eq1 : h*U=d*A-C) (eq2 : h*V=d*B-D) (hp : 0<h)
    (dp : 0≤d) (diff : B<A) (gap : C-D≤d) :
    V≤U := by
  apply le_of_mul_le_mul_left _ hp
  have ord := mul_le_mul_of_nonneg_left (show B+1≤A by omega) dp
  rw [mul_add,mul_one] at ord
  omega

end Rounding
#print axioms Rounding.bounds
#print axioms Rounding.precise
#print axioms Rounding.margin
end PalletLoading.Staggered.Stacks

/-! A sufficient system of inequalities for the downward rounding.
The input has two lists of prefixes and a nondecreasing total per row. -/
namespace PalletLoading.Staggered.Stacks

structure Ramp (a b h d x t n K m : ℕ) (k : ℕ → ℕ) (P D U : ℕ → ℤ) : Prop where
  inv : h*b=d*a+1
  ap : 0<a
  bp : 0<b
  hp : 0<h
  xp : 0<x
  np : 0<n
  room : h*n≤a
  upper : ∀ j, j<n → k j≤K
  order : ∀ j, j+1<n → k (j+1)≤k j
  sum : total n k=m
  p0 : P 0=0
  pn : P n=(x:ℤ)*t
  d0 : D 0=0
  u0 : U 0=0
  ux : U x=D n
  dMono : ∀ j, j<n → D j≤D (j+1)
  uMono : ∀ i, i<x → U i≤U (i+1)
  dStep : ∀ j, j+1<n → D (j+1)-D j≤D (j+2)-D (j+1)+d
  uStep : ∀ i, i+1<x → U (i+1)-U i≤d
  right : ∀ i, i<x → ∃ z : ℤ, d*((i:ℤ)*t)-U i=h*z
  top : ∀ j, j≤n → d*P j-D j=h*((total j k:ℤ)*b)
  size : ∀ j, j<n → (h:ℤ)*x≤P (j+1)-P j
  larger : ∀ j, j+1<n → 2*((h:ℤ)*x)≤P (j+1)-P j
  dec : ∀ j, j+1<n → P (j+2)-P (j+1) ≤ P (j+1)-P j

theorem betweenEnds {f : ℕ → ℤ} {n : ℕ} (ord : ∀ j, j<n → f j≤f (j+1))
    {j : ℕ} (hj : j≤n) : f 0≤f j ∧ f j≤f n := by
  have step (k l : ℕ) (h : k≤l) (m : l≤n) : f k ≤ f l := by
    induction l with
    | zero => rw [show k=0 by omega]
    | succ l ih =>
      by_cases e : k=l+1
      · rw [e]
      exact (ih (by omega) (by omega)).trans (ord _ m)
  exact ⟨step _ _ (by omega) hj,step _ _ hj (le_refl _)⟩

namespace Ramp
open Rounding
variable {a b h d x t n K m i j : ℕ} {k : ℕ → ℕ} {P D U : ℕ → ℤ}

def gap (D U : ℕ → ℤ) (n i j : ℕ) := max 0 (U i+D j-D n)
def horizontal (a h x n : ℕ) (P D U : ℕ → ℤ) (i j : ℕ) :=
  down a h x (i*P j) (gap D U n i j)
def vertical (a b d h x n : ℕ) (P D U : ℕ → ℤ) (i j : ℕ) :=
  stock a b d h x (i*P j) (gap D U n i j)

variable (r : Ramp a b h d x t n K m k P D U)
include r

theorem potential :
    Potential a b h d x t n K m k
      (horizontal a h x n P D U) (gap D U n) (vertical a b d h x n P D U) := by
  have hp : (0:ℤ)<h := by exact_mod_cast r.hp
  have xp : (0:ℤ)<x := by exact_mod_cast r.xp
  have inv : (h:ℤ)*b=d*(a:ℤ)+1 := by exact_mod_cast r.inv
  let F := horizontal a h x n P D U
  let T := vertical a b d h x n P D U
  let G := gap D U n
  have z (i j : ℕ) : (h:ℤ)*T i j=d*F i j-G i j :=
    scale inv _ _ _
  have approx (i j : ℕ) :
      (x:ℤ)*F i j ≤ i*P j ∧ i*P j < (x:ℤ)*F i j+(h:ℤ)*x :=
    bounds hp xp _ _ _
  have ult (i : ℕ) (hi : i≤x) : 0≤U i ∧ U i≤D n := by
    simpa only [r.u0,r.ux] using betweenEnds r.uMono hi
  have dlt (j : ℕ) (hj : j≤n) : 0≤D j ∧ D j≤D n := by
    simpa only [r.d0] using betweenEnds r.dMono hj
  have topF (j : ℕ) (hj : j≤n) : F x j=P j := by
    have g : G x j = D j := by
      have := dlt j hj
      dsimp [G,gap]
      rw [r.ux]
      omega
    apply precise (G:=G x j) (t:=(total j k:ℤ)*b) hp xp inv rfl
    rw [g,r.top _ hj]
  have right (i : ℕ) (hi : i≤x) : F i n=(i:ℤ)*t := by
    by_cases ex : i=x
    · subst i
      exact (topF n le_rfl).trans r.pn
    have g : G i n=U i := by
      have := ult i hi
      dsimp [G,gap]
      omega
    obtain ⟨v,hv⟩ := r.right i (by omega)
    apply precise (G:=G i n) (t:=v) hp xp inv
    · rw [r.pn];ring
    rw [g,hv]
  have rise (i l j : ℕ) (hi : i<x) (hj : j<n) :
      rowStep F l j ≤ rowStep F i (j+1) := by
    apply le_of_lt
    apply margin xp (approx (i+1) (j+1)).2 (approx (l+1) j).1
      (approx l j).2 (approx i (j+1)).1
    have eq : ((i+1:ℕ):ℤ)*P (j+1)-((l+1:ℕ):ℤ)*P j+l*P j-i*P (j+1) =
        P (j+1)-P j := by push_cast;ring
    rw [eq]
    by_cases e : j+1=n
    · right
      refine ⟨r.size j hj,?_⟩
      rw [e,right _ hi,r.pn];ring
    exact Or.inl (r.larger j (by omega))
  refine ⟨r.inv,r.ap,r.bp,r.hp,r.xp,r.np,r.room,r.upper,r.order,r.sum,?_,right,
    fun i _ j _ => z i j,?_,?_,?_,fun i hi j hj => rise i i j hi hj,
    fun i hi j hj => rise i (i+1) j (by omega) hj,?_⟩
  · intro i hi
    have qi := ult _ hi
    simp [horizontal,gap,r.d0,r.p0,max_eq_left (sub_nonpos.mpr qi.2),down,divDown]
  · intro i hi j hj
    exact growing (r.uMono _ hi) (r.dMono _ hj) _
  · intro j hj
    have qj := dlt _ hj
    simp [vertical,gap,r.u0,max_eq_left (sub_nonpos.mpr qj.2),stock,divDown]
  · intro j hj
    have gj : G x j=D j := by
      have := dlt _ hj
      dsimp [G,gap]
      rw [r.ux]
      omega
    apply mul_left_cancel₀ hp.ne'
    have eq := z x j
    rw [topF j hj,gj,r.top j hj] at eq
    exact eq
  · intro i hi j hj
    have dp : (0:ℤ)≤d := by omega
    apply lift_delta (delta_edge (z (i+1) j) (z (i+1) (j+1)))
      (delta_edge (z i (j+1)) (z i (j+2))) hp dp
    · apply margin xp (approx (i+1) (j+1)).2 (approx i (j+2)).1
        (approx i (j+1)).2 (approx (i+1) j).1
      left
      have mul := mul_le_mul_of_nonneg_left (r.dec _ hj) (show (0:ℤ)≤i by omega)
      push_cast
      nlinarith only [mul,r.larger _ hj]
    have u := across (r.uStep _ hi) dp (r.dStep _ hj)
      (r.dMono j (by omega)) (r.dMono (j+1) hj) (U i) (D n)
    rw [show U i+(U (i+1)-U i)=U (i+1) by omega] at u
    exact u

end Ramp
#print axioms Ramp.potential
end PalletLoading.Staggered.Stacks

/-! The balanced split of the two totals satisfies the margins
needed by the rounding argument whenever m exceeds the loss E. -/
namespace PalletLoading.Staggered.Stacks

variable {a b h d x t n K m E : ℕ}

theorem distribute (r : Request a b h d x t K m E) (big : E<m) :
    ∃ n k P D U, Ramp a b h d x t n K m k P D U := by
  obtain ⟨w,wh,q,wt,loss⟩ := r.slack
  obtain ⟨n,np,ne,nm,nd,nk,twice⟩ := r.split big
  let k := loadAt m n
  let v := loadAt E n
  let P (j : ℕ) : ℤ := a*(total j k:ℤ)+total j v
  let D (j : ℕ) : ℤ := d*(total j v:ℤ)-total j k
  let U (i : ℕ) : ℤ := if i=x then D n else i*(w:ℤ)
  have sum : total n k=m := load_sum m np
  have vs : total n v=E := load_sum E np
  have inv : (h:ℤ)*b=d*(a:ℤ)+1 := by exact_mod_cast r.side
  have ht : (h:ℤ)*x<a := by exact_mod_cast r.room
  have kp (j : ℕ) : 1≤k j := load_pos nm np j
  have vp (j : ℕ) : 1≤v j := load_pos ne np j
  have dp (j : ℕ) : D (j+1)-D j=d*(v j:ℤ)-k j := by
    unfold D
    rw [total_succ,total_succ]
    push_cast
    ring
  have step (j : ℕ) : P (j+1)-P j=a*(k j:ℤ)+v j := by
    unfold P
    rw [total_succ,total_succ]
    push_cast
    ring
  have below : (x:ℤ)*w≤D n := by
    rw [show D n=d*(E:ℤ)-m by unfold D;rw [vs,sum]]
    have eq : (E:ℤ)*d=m+x*(w:ℤ)+h*(q:ℤ) := by exact_mod_cast loss
    have pos : (0:ℤ)≤h*(q:ℤ) := by exact_mod_cast Nat.zero_le _
    rw [mul_comm (d:ℤ)]
    omega
  have hd := r.hd
  have hx := r.hp
  have xp := r.pos
  refine ⟨n,k,P,D,U,r.side,r.ap,r.ap.trans r.ab,by omega,xp,np,
    (Nat.mul_le_mul_left h (nm.trans r.short.le)).trans r.room.le,
    fun j _ => load_le nk np j,fun j _ => load_dec m n j,sum,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [P,total]
  · unfold P
    rw [vs,sum,mul_comm]
    exact_mod_cast r.eqn.symm
  · simp [D,total]
  · simp [U,xp.ne]
  · simp [U]
  · intro j _
    have kd : k j≤d := load_le nd np j
    have m1 := kd.trans (Nat.le_mul_of_pos_right d (vp j))
    have m2 : (k j:ℤ)≤d*(v j:ℤ) := by exact_mod_cast m1
    have := dp j
    omega
  · intro i hi
    unfold U
    rw [if_neg hi.ne]
    split_ifs with eq
    · have h1 : (i:ℤ)*w≤x*(w:ℤ) := by exact_mod_cast Nat.mul_le_mul_right w hi.le
      exact h1.trans below
    push_cast
    rw [add_mul,one_mul]
    omega
  · intro j _
    have gap : v j≤v (j+1)+1 := by unfold v loadAt;split_ifs <;> omega
    have z : d*(v j:ℤ) ≤ d*(v (j+1):ℤ)+d := by
      exact_mod_cast (show d*v j ≤ d*v (j+1)+d by
        simpa only [Nat.mul_succ] using Nat.mul_le_mul_left d gap)
    have h1 : k (j+1)≤k j := load_dec m n j
    rw [dp j,dp (j+1)]
    omega
  · intro i hi
    unfold U
    rw [if_neg hi.ne,if_neg (show i≠x by omega)]
    push_cast
    rw [add_mul,one_mul]
    omega
  · intro i hi
    refine ⟨(i:ℤ)*(t*b/a:ℕ),?_⟩
    have ht' : (t:ℤ)*d=h*((t*b/a:ℕ):ℤ)+w := by exact_mod_cast wt
    have e := congrArg (fun z => (i:ℤ)*z) ht'
    dsimp only at e
    unfold U
    rw [if_neg hi.ne]
    nlinarith only [e]
  · intro j _
    have aux := congrArg (fun z => z*(total j k:ℤ)) inv
    dsimp only at aux
    unfold P D
    nlinarith only [aux]
  · intro j _
    have lo : (a:ℤ)≤a*(k j:ℤ) := by exact_mod_cast Nat.le_mul_of_pos_right a (kp j)
    rw [step j]
    omega
  · intro j hj
    have ke : 2≤k j := two_before_last twice hj
    have lo : (a:ℤ)*2≤a*(k j:ℤ) := by exact_mod_cast Nat.mul_le_mul_left a ke
    rw [step j]
    omega
  · intro j _
    rw [step j,step (j+1)]
    have h1 : a*(k (j+1):ℤ) ≤ a*(k j:ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left a (load_dec m n j)
    have h2 : v (j+1)≤v j := load_dec E n j
    omega

theorem many (r : Request a b h d x t K m E) (big : E<m) (J : ℕ) :
    Front ((K*a+t)*b) a b (fun _ => ((J+1)*a+h*x)*b) (E*b) := by
  obtain ⟨_,_,_,_,_,ramp⟩ := distribute r big
  exact ramp.potential.table.fill r.eqn J

#print axioms distribute
#print axioms many
end PalletLoading.Staggered.Stacks
