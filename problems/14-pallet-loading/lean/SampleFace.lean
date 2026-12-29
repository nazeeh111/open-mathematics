import SampleOriginal
import Mathlib.Data.Nat.GCD.Basic

/-!
A supporting line through the two pure width profiles.
Write W/b = gp and W/a = gr, where division on natural numbers
rounds down and p,r are coprime. On the other wall let Z be the
maximum value of ri+pj among profiles ib+ja≤H.

At the optimal total gZ, the two tables force an arithmetic progression
of splits. To read the endpoints of the maximizing face we multiply
both coefficients by H+1 and add one to a single coefficient. This
perturbation preserves strict comparisons and breaks ties exactly.
-/

namespace PalletLoading.Support.Sampling.Progression
open AxisChange Finset

variable {W H a b g p r u v m z k l Z i j D : ℕ}

/-- The line joining the two extreme pure profiles supports every
fitting sum on the width. -/
structure Width (W a b g p r : ℕ) : Prop where
  ha : 0<a
  hb : 0<b
  hg : 0<g
  hp : 0<p
  hr : 0<r
  cop : Nat.Coprime p r
  long : W/b=g*p
  short : W/a=g*r
  support : FitsInto W b a (g*p*r) r p

/-- The endpoints of the maximizing face are (i+pD,j) and (i,j+rD).
An endpoint may be shared, corresponding to D=0. -/
structure Face (H a b p r Z i j D : ℕ) : Prop where
  bound : FitsInto H b a Z r p
  first : (i+p*D)*b+j*a≤H
  last : i*b+(j+r*D)*a≤H
  value : (i+p*D)*r+j*p=Z
  ends : ∀ x y : ℕ, x*b+y*a≤H → x*r+y*p=Z → x≤i+p*D ∧ y≤j+r*D

theorem Face.last_value (f : Face H a b p r Z i j D) : i*r+(j+r*D)*p=Z := by
  rw [← f.value]
  ring

/-- Two maximizations over the finite set of tight sums produce the
extreme coefficients. Coprimality supplies the common integer step. -/
theorem face_exists (ha : 0<a) (hb : 0<b) (hp : 0<p) (co : Nat.Coprime p r)
    (H : ℕ) : ∃ i j D, Face H a b p r (wall H b a r p) i j D := by
  let L := (range (H+1) ×ˢ range (H+1)).filter
    (fun x : ℕ×ℕ => x.1*b+x.2*a≤H)
  let Z := wall H b a r p
  let cost (x : ℕ×ℕ) := x.1*r+x.2*p
  let S := L.filter (fun x => cost x=Z)
  have ne : L.Nonempty := ⟨(0,0),by simp [L]⟩
  obtain ⟨x,mem,hit⟩ := exists_mem_eq_sup L ne cost
  have eq : Z=cost x := (wall_eq hb ha).trans hit
  have non : S.Nonempty := ⟨x,mem_filter.mpr ⟨mem,eq.symm⟩⟩
  obtain ⟨⟨I,j⟩,x₀,left⟩ := exists_max_image S Prod.fst non
  obtain ⟨⟨i,J⟩,x₁,right⟩ := exists_max_image S Prod.snd non
  have first : I*b+j*a≤H := (mem_filter.mp (mem_filter.mp x₀).1).2
  have last : i*b+J*a≤H := (mem_filter.mp (mem_filter.mp x₁).1).2
  have c₀ : I*r+j*p=Z := (mem_filter.mp x₀).2
  have c₁ : i*r+J*p=Z := (mem_filter.mp x₁).2
  have lo : i≤I := left _ x₁
  have hi : j≤J := right _ x₀
  have delta : (I-i)*r=(J-j)*p := by
    rw [Nat.sub_mul,Nat.sub_mul]
    omega
  have div : p∣(I-i)*r := by rw [delta]; exact dvd_mul_left _ _
  obtain ⟨D,d⟩ := co.dvd_of_dvd_mul_right div
  have e : J-j=r*D := by
    apply Nat.eq_of_mul_eq_mul_right hp
    rw [← delta,d]
    ring
  have a₀ : i+p*D=I := by omega
  have a₁ : j+r*D=J := by omega
  refine ⟨i,j,D,(wall_le_iff hb ha).mp le_rfl,?_,?_,?_,?_⟩
  · rwa [a₀]
  · rwa [a₁]
  · rwa [a₀]
  · intro y z fit tight
    have yi : y≤H := (Nat.le_mul_of_pos_right _ hb).trans (by omega)
    have zj : z≤H := (Nat.le_mul_of_pos_right _ ha).trans (by omega)
    have m : (y,z) ∈ S := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le yi),
        mem_range.mpr (Nat.lt_succ_of_le zj)⟩,fit⟩,tight⟩
    rw [a₀,a₁]
    exact ⟨left _ m,right _ m⟩

private theorem perturb (hv : 0<v) (fit : FitsInto H u v Z m z) {d : ℕ}
    (best : ∀ i j : ℕ, i*u+j*v≤H → i*m+j*z=Z → j≤d) :
    FitsInto H u v (Z*(H+1)+d) (m*(H+1)) (z*(H+1)+1) := by
  intro i j old
  rw [show i*(m*(H+1))+j*(z*(H+1)+1)=(i*m+j*z)*(H+1)+j by ring]
  rcases lt_or_eq_of_le (fit i j old) with lt|eq
  · have step := Nat.mul_le_mul_right (H+1) (show i*m+j*z+1≤Z from lt)
    rw [add_mul,one_mul] at step
    have := Nat.le_mul_of_pos_right j hv
    omega
  · exact Nat.add_le_add (Nat.mul_le_mul_right _ eq.le) (best i j old eq)

private theorem end_height (hm : 0<m)
    (x : FitsInto W u v ((W/u)*m) m z) (h : RealTable W H u v k l) :
    ∃ c, Upper H u v l (W/u) c ∧ k*z≤c*m := by
  obtain ⟨c,_,f⟩ := h.first
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  have s : Supports W u v ((z:ℝ)/m) (((W/u:ℕ):ℝ)+0) := by
    intro i j ij
    have e : (i:ℝ)*m+j*(z:ℝ)≤((W/u:ℕ):ℝ)*m := by exact_mod_cast x i j ij
    apply le_of_mul_le_mul_right _ mp
    rw [add_zero,add_mul,mul_assoc,div_mul_cancel₀ _ mp.ne']
    exact e
  have a := f.along _ 0 (div_nonneg (Nat.cast_nonneg z) mp.le) le_rfl zero_le_one s
  have b := mul_le_mul_of_nonneg_right a mp.le
  rw [mul_assoc,div_mul_cancel₀ _ mp.ne',sub_zero,one_mul,zero_mul,add_zero] at b
  exact ⟨c,f.left,by exact_mod_cast b⟩

/-- A single table at the slope through the two pure width profiles
bounds the total. This remains true even when the other unit is ignored. -/
theorem Width.limit (w : Width W a b g p r) (f : Face H a b p r Z i j D)
    (h : RealTable W H b a l k) : k+l≤g*Z := by
  obtain ⟨c,u,v⟩ := end_height w.hr (by rw [w.long]; exact w.support) h
  have b := u.integral w.hr f.bound
  rw [w.long] at b
  apply Nat.le_of_mul_le_mul_right _ w.hp
  rw [add_mul,show g*Z*p=g*p*Z by ring]
  omega

private theorem exact_edge (hv : 0<v) (hm : 0<m) (co : Nat.Coprime m z)
    (width : W/u=g*z) (x : FitsInto W u v ((W/u)*m) m z)
    (y : FitsInto H u v Z m z) {d : ℕ}
    (best : ∀ i j : ℕ, i*u+j*v≤H → i*m+j*z=Z → j≤d)
    (h : RealTable W H u v k l) (t : k+l=g*Z) :
    m∣k ∧ l≤g*z*d := by
  obtain ⟨c,f,lo⟩ := end_height hm x h
  have hi := f.integral hm y
  rw [width] at hi
  have balance : k*z+l*z=g*z*Z := by rw [← add_mul,t]; ring
  have eq : k*z=c*m := by omega
  have div : m∣k*z := by rw [eq]; exact dvd_mul_left _ _
  refine ⟨co.dvd_of_dvd_mul_right div,?_⟩
  have b := f.integral (Nat.mul_pos hm (Nat.succ_pos H)) (perturb hv y best)
  rw [width] at b
  have prod := congrArg (fun t => t*(H+1)) balance
  rw [eq] at prod
  linarith only [prod,b]

/-- At equality the possible k form a subprogression of step pr.
The construction supplies every term, including both endpoints. -/
def Term (g p r j D k : ℕ) : Prop :=
  ∃ t : ℕ, t≤g*D ∧ k=g*p*j+p*r*t

theorem Width.necessary (w : Width W a b g p r) (f : Face H a b p r Z i j D)
    (x : RealTable W H a b k l) (y : RealTable W H b a l k)
    (t : k+l=g*Z) : Term g p r j D k := by
  have xb : FitsInto W b a ((W/b)*r) r p := by rw [w.long]; exact w.support
  have xa : FitsInto W a b ((W/a)*p) p r := by
    rw [w.short,show g*r*p=g*p*r by ring]
    exact exchange w.support
  obtain ⟨dr,hi⟩ := exact_edge w.ha w.hr w.cop.symm w.long xb f.bound
    (fun a b old eq => (f.ends a b old eq).2) y ((add_comm l k).trans t)
  have best (x y : ℕ) (fit : x*a+y*b≤H) (eq : x*p+y*r=Z) : y≤i+p*D :=
    (f.ends y x (by rwa [add_comm]) (by rwa [add_comm])).1
  obtain ⟨dp,lo⟩ := exact_edge w.hb w.hp w.cop w.short xa (exchange f.bound) best x t
  have sum : g*p*j+g*r*(i+p*D)=g*Z := by rw [← f.value]; ring
  have lower : g*p*j≤k := by omega
  have pd : p∣k-g*p*j := Nat.dvd_sub dp (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have rd : r∣k-g*p*j := by
    rw [show k-g*p*j=g*r*(i+p*D)-l by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) dr
  obtain ⟨q,eq⟩ := w.cop.mul_dvd_of_dvd_of_dvd pd rd
  refine ⟨q,?_,by omega⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos w.hp w.hr)
  rw [← eq]
  rw [show g*p*(j+r*D)=g*p*j+p*r*(g*D) by ring] at hi
  omega

#print axioms face_exists
#print axioms Width.limit
#print axioms Width.necessary
end PalletLoading.Support.Sampling.Progression
