import GridSegment
import Mathlib.Tactic.Linarith

/-! A symbolic passage from signed counts to a packing, including
clipping, the full end strip, and the exact unused area. -/
namespace PalletLoading.Staggered.Stacks
open Finset Grids Blocks

variable {a b d h n t s m E K J i j W H : ℕ}
variable {B Z : ℕ → ℕ → ℤ} {k : ℕ → ℕ}

def clip (z : ℤ) (l : ℕ) : ℕ := min z.toNat l

structure Table (a b h d s t n K m : ℕ) (k : ℕ → ℕ) (B Z : ℕ → ℕ → ℤ) : Prop where
  inv : h*b=d*a+1
  ap : 0<a
  bp : 0<b
  hp : 0<h
  sp : 0<s
  np : 0<n
  room : h*n≤a
  upper : ∀ j, j<n → k j≤K
  order : ∀ j, j+1<n → k (j+1)≤k j
  sum : total n k=m
  zero : ∀ i, i<s → B i 0=0
  last : ∀ i, i<s → B i n=t
  step : ∀ i, i<s → ∀ j, j<n → B i j≤B i (j+1)
  link : ∀ i, i+1<s → ∀ j, j<n → B (i+1) j≤B i (j+1)
  first : ∀ j, j<n → Z 0 j=0
  final : ∀ j, j<n → Z s j=(k j:ℤ)*b
  gain : ∀ i, i<s → ∀ j, j<n →
    (h:ℤ)*(Z (i+1) j-Z i j) ≤ (d:ℤ)*(B i (j+1)-B i j)
  cross : ∀ i, i<s → ∀ j, j+1<n → clip (Z i (j+1)) (k (j+1)*b) ≤ clip (Z (i+1) j) (k j*b)

theorem clip_le {x y : ℤ} {p q : ℕ} (le : x≤y) (pq : p≤q) : clip x p≤clip y q := by
  unfold clip
  omega

theorem slope {u v x y : ℤ} {cap : ℕ} (hp : 0<h) (side : h*b=d*a+1)
    (small : 0≤u) (ord : u≤v) (gain : (h:ℤ)*(y-x) ≤ (d:ℤ)*(v-u)) :
    clip y cap*a ≤ clip x cap*a+(v.toNat-u.toNat)*b := by
  by_cases le : clip y cap ≤ clip x cap
  · exact (Nat.mul_le_mul_right _ le).trans (Nat.le_add_right _ _)
  have step : (clip y cap:ℤ)-clip x cap ≤ y-x := by unfold clip at *;omega
  have coeff : (h:ℤ)*b=d*(a:ℤ)+1 := by exact_mod_cast side
  have p : (0:ℤ)<h := by omega
  have boost := mul_le_mul_of_nonneg_left step p.le
  have mv := mul_le_mul_of_nonneg_left (boost.trans gain) (show (0:ℤ)≤a by omega)
  have full := congrArg (fun z : ℤ => z*(v-u)) coeff
  dsimp only at full
  have val : ((clip y cap:ℤ)-clip x cap)*a ≤ (v-u)*b := by
    apply le_of_mul_le_mul_left _ p
    nlinarith only [mv,full,ord]
  have eq : ((v.toNat-u.toNat:ℕ):ℤ)=v-u := by omega
  have out : (clip y cap:ℤ)*a ≤ (clip x cap:ℤ)*a + ((v.toNat-u.toNat:ℕ):ℤ)*b := by
    rw [eq]
    rw [sub_mul] at val
    omega
  exact_mod_cast out

namespace Table
variable (p : Table a b h d s t n K m k B Z)
include p

theorem limits (hi : i<s) (hj : j≤n) : 0≤B i j ∧ B i j≤t := by
  have mono (u v : ℕ) (l : u≤v) (r : v≤n) : B i u ≤ B i v := by
    induction v with
    | zero => rw [show u=0 by omega]
    | succ v ih =>
      by_cases eq : u=v+1
      · rw [eq]
      exact (ih (by omega) (by omega)).trans (p.step i hi v r)
  exact ⟨by simpa only [p.zero i hi] using mono 0 j (by omega) hj,
         by simpa only [p.last i hi] using mono j n hj (by omega)⟩

theorem row (hi : i<s) :
    SpanRow a b t n (K*b) (fun j => (B i j).toNat)
      (fun j => clip (Z i j) (k j*b)) (fun j => clip (Z (i+1) j) (k j*b)) := by
  refine ⟨by simp [p.zero i hi],by simp [p.last i hi],?_,?_,?_,p.cross _ hi⟩
  · intro j hj
    have u := p.step i hi j hj
    have top := (p.limits hi (show j+1≤n from hj)).2
    omega
  · intro j hj
    have u := Nat.mul_le_mul_right b (p.upper j hj)
    unfold clip
    omega
  · intro j hj
    have lo := (p.limits hi hj.le).1
    have ord := p.step i hi j hj
    have top := (p.limits hi (show j+1≤n from hj)).2
    have c := slope (cap:=k j*b) p.hp p.inv lo ord (p.gain i hi j hj)
    have eq : (t-(B i j).toNat)*b = (t-(B i (j+1)).toNat)*b+
        ((B i (j+1)).toNat-(B i j).toNat)*b := by
      rw [← Nat.add_mul,show t-(B i (j+1)).toNat+((B i (j+1)).toNat-(B i j).toNat)
        =t-(B i j).toNat by omega]
    dsimp only [left,right]
    omega

theorem fill (ar : s*t=m*a+E) (J : ℕ) :
    Front ((K*a+t)*b) a b (fun _ => ((J+1)*a+h*s)*b) (E*b) := by
  let X (i j : ℕ) := clip (Z i j) (k j*b)
  have init (j : ℕ) (hj : j<n) : X 0 j=0 := by simp [X,p.first j hj,clip]
  have endX (j : ℕ) (hj : j<n) : X s j=k j*b := by
    have := p.final j hj
    unfold X clip
    have he : Z s j = ((k j*b:ℕ):ℤ) := by rw [this,Nat.cast_mul]
    rw [he,Int.toNat_natCast,min_self]
  obtain ⟨e,L,f,ord,sh,cnt⟩ := fill_steps p.inv (dvd_mul_left _ _) p.np p.sp
    (fun i j => (B i j).toNat) X (fun _ hi => p.row hi)
    (fun i hi j hj => by have := p.link _ hi _ hj;dsimp only;omega) init rfl
    (initial (d:=d) (t:=t) (n:=n) (a:=a) (b:=b) (N:=K*b))
  have tc : total n (X s)=m*b := by
    have eq : (∑ j ∈ range n, X s j) = ∑ j ∈ range n, k j*b :=
      sum_congr rfl (fun j hj => endX j (mem_range.mp hj))
    rw [total,eq,←sum_mul]
    exact congrArg (·*b) p.sum
  have ce : e=E*b := by
    rw [tc,zero_add,mul_zero,zero_mul,add_zero,← Nat.mul_assoc s t b,
      ar, Nat.add_mul, Nat.mul_right_comm m a b,add_comm (m*b*a)] at cnt
    exact Nat.add_right_cancel cnt
  have nd : n*d≤b := by
    apply le_of_mul_le_mul_right _ p.ap
    have cap := Nat.mul_le_mul_right b p.room
    calc
      n*d*a ≤ n*(d*a+1) := by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ (by omega)
      _ = h*n*b := by rw [← p.inv];ring
      _ ≤ b*a := by rwa [Nat.mul_comm b a]
  have edge (j : ℕ) (hj : j<n) : b ∣ L j := by
    obtain ⟨r,_,eq⟩ := sh j hj
    rw [eq,endX j hj]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have wd : b ∣ t*b+K*b*a := dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (nd.trans (Nat.le_mul_of_pos_left b (Nat.succ_pos J)))
  have ready := f.top ord (dvd_mul_left _ _) wd edge (dvd_mul_left a v)
  have height : 0+s*(h*b)+n*(d*a)+v*a=((J+1)*a+h*s)*b := by
    calc
      _ = (n*d+v)*a+s*(h*b) := by ring
      _ = _ := by rw [←hv,Nat.succ_eq_add_one];ring
  rw [height,ce,show t*b+K*b*a=(K*a+t)*b by ring] at ready
  exact ready

end Table
#print axioms Table.row
#print axioms Table.fill
end PalletLoading.Staggered.Stacks

/-! Prefix sums in the layer and lane indices. A supermodular table
controls the widths of the unoccupied intervals. -/
namespace PalletLoading.Staggered.Stacks
variable {a b h d x t n K m E i j : ℕ}
variable {k : ℕ → ℕ} {F G T : ℕ → ℕ → ℤ}

def rowStep (F : ℕ → ℕ → ℤ) (i j : ℕ) := F (i+1) j-F i j
def edgeStep (F : ℕ → ℕ → ℤ) (i j : ℕ) := F i (j+1)-F i j

structure Potential (a b h d x t n K m : ℕ) (k : ℕ → ℕ) (F G T : ℕ → ℕ → ℤ) : Prop where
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
  left : ∀ i, i≤x → F i 0=0
  right : ∀ i, i≤x → F i n=(i:ℤ)*t
  scale : ∀ i, i≤x → ∀ j, j≤n → (h:ℤ)*T i j=d*F i j-G i j
  mixed : ∀ i, i<x → ∀ j, j<n → edgeStep G i j≤edgeStep G (i+1) j
  base : ∀ j, j≤n → T 0 j=0
  top : ∀ j, j≤n → T x j=(total j k:ℤ)*b
  step : ∀ i, i<x → ∀ j, j<n → rowStep F i j≤rowStep F i (j+1)
  link : ∀ i, i+1<x → ∀ j, j<n → rowStep F (i+1) j≤rowStep F i (j+1)
  shift : ∀ i, i+1<x → ∀ j, j+1<n → edgeStep T i (j+1) ≤ edgeStep T (i+1) j

theorem total_succ (k : ℕ → ℕ) (j : ℕ) : total (j+1) k=total j k + k j :=
  Finset.sum_range_succ _ _

theorem delta_edge (lo : (h:ℤ)*T i j=d*F i j-G i j)
    (hi : (h:ℤ)*T i (j+1)=d*F i (j+1)-G i (j+1)) :
    (h:ℤ)*edgeStep T i j=d*edgeStep F i j-edgeStep G i j := by
  unfold edgeStep
  rw [mul_sub,hi,lo,mul_sub]
  omega

theorem mixed_gain (prior : (h:ℤ)*edgeStep T i j=d*edgeStep F i j-edgeStep G i j)
    (curr : (h:ℤ)*edgeStep T (i+1) j=d*edgeStep F (i+1) j-edgeStep G (i+1) j)
    (mix : edgeStep G i j≤edgeStep G (i+1) j) :
    (h:ℤ)*(edgeStep T (i+1) j-edgeStep T i j) ≤
      d*(rowStep F i (j+1)-rowStep F i j) := by
  rw [mul_sub,curr,prior]
  unfold edgeStep rowStep at *
  simp only [mul_sub]
  omega

theorem Potential.table (p : Potential a b h d x t n K m k F G T) :
    Table a b h d x t n K m k (rowStep F) (edgeStep T) := by
  have top (j : ℕ) (hj : j<n) : edgeStep T x j=(k j:ℤ)*b := by
    rw [edgeStep,p.top _ hj,p.top _ hj.le,total_succ,Nat.cast_add,add_mul]
    omega
  refine ⟨p.inv,p.ap,p.bp,p.hp,p.xp,p.np,p.room,p.upper,p.order,p.sum,
    ?_,?_,p.step,p.link,?_,top,?_,?_⟩
  · intro i hi
    rw [rowStep,p.left _ hi,p.left _ hi.le,sub_zero]
  · intro i hi
    rw [rowStep,p.right _ hi,p.right _ hi.le,Nat.cast_succ,add_mul,one_mul]
    omega
  · intro j hj
    rw [edgeStep,p.base _ hj,p.base _ hj.le,sub_zero]
  · intro i hi j hj
    exact mixed_gain
      (delta_edge (p.scale _ hi.le _ hj.le) (p.scale _ hi.le _ hj))
      (delta_edge (p.scale _ hi _ hj.le) (p.scale _ hi _ hj)) (p.mixed _ hi _ hj)
  · intro i hi j hj
    have cap := Nat.mul_le_mul_right b (p.order _ hj)
    by_cases eq : i+1=x
    · rw [eq,top _ (by omega),← Nat.cast_mul]
      unfold clip
      rw [Int.toNat_natCast,min_self]
      exact (min_le_right _ _).trans cap
    exact clip_le (p.shift _ (by omega) _ hj) cap

#print axioms Potential.table
end PalletLoading.Staggered.Stacks
