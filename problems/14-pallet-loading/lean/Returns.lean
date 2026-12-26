import LongMultiples
import StepRun

/-! A staircase may reset its horizontal position by any positive number
of whole periods that fit to the left of its horizontal block. -/
namespace PalletLoading.Returns
open Grids Lines Samples Finset

variable {W a b n m F G P Q s d i j k r x y u z : ℕ}

/-- All boxes fit under the current cut, except that to the right of P
the boxes may extend one row further. -/
private def Under (W F P : ℕ) (p : Box) : Prop :=
  p.x+p.w≤W ∧ p.y+p.h≤F+1 ∧ (p.y+p.h≤F ∨ P≤p.x)

private def Over (F P : ℕ) (p : Box) : Prop :=
  F≤p.y ∧ (F+1≤p.y ∨ p.x+p.w≤P)

private def Front (W a b F P n : ℕ) : Prop :=
  ∃ L : List Box, (∀ p ∈ L, Aligned a b p) ∧
    (∀ p ∈ L, Under W F P p) ∧ L.Pairwise Apart ∧
    (L.map Weight).sum=n*(a*b)

private theorem append (base : Front W a b F P n) (L : List Box)
    (h : F<G)
    (fit : ∀ p ∈ L, Under W G Q p ∧ Over F P p)
    (sep : L.Pairwise Apart) (align : ∀ p ∈ L, Aligned a b p)
    (cnt : (L.map Weight).sum=m*(a*b)) :
    Front W a b G Q (n+m) := by
  obtain ⟨T,aT,fT,sT,cT⟩ := base
  refine ⟨T++L,?_,?_,?_,?_⟩
  · intro p hp
    exact (List.mem_append.mp hp).elim (aT p) (align p)
  · intro p hp
    rcases List.mem_append.mp hp with l|r
    · have g := fT p l
      unfold Under at *
      omega
    · exact (fit p r).1
  · rw [List.pairwise_append]
    refine ⟨sT,sep,?_⟩
    intro p hp q hq
    have g := fT p hp
    have t := (fit q hq).2
    unfold Under at g
    unfold Over at t
    unfold Apart
    omega
  · rw [List.map_append,List.sum_append,cT,cnt,Nat.add_mul]

private theorem init (s k : ℕ) (side : b=d*a+1) :
    Front ((k*a+s)*b) a b (d*a) (s*b) (k*b+s*d) := by
  let L : List Box := [⟨0,0,s*b,d*a⟩, ⟨s*b,0,k*b*a,b⟩]
  refine ⟨L,?_,?_,?_,?_⟩
  · intro p hp
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact .inr ⟨dvd_mul_left _ _,dvd_mul_left _ _⟩
    · exact .inl ⟨dvd_mul_left _ _,dvd_refl _⟩
  · have w : (k*a+s)*b=k*b*a+s*b := by ring
    simp [L,Under]
    all_goals omega
  · simp [L,List.pairwise_cons,Apart]
  · simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Weight]
    ring

private def row (x y w F z b : ℕ) : List Box :=
  [⟨0,F,x,b⟩,⟨x,F+1,w,z⟩,⟨x+w,F+1,y,b⟩]

private theorem row_geometry {w : ℕ}
    (side : b=z+1) (room : x≤P) (width : W=x+w+y) :
    (∀ p ∈ row x y w F z b, Under W (F+b) (x+w) p ∧ Over F P p) ∧
      (row x y w F z b).Pairwise Apart := by
  constructor
  · simp [row,Under,Over]
    all_goals omega
  · simp [row,List.pairwise_cons,Apart]

private theorem advance (side : b=d*a+1)
    (base : Front ((k*a+s)*b) a b F (x*a+s*b) n)
    (le : y≤k*b) (cost : y≤x+d*s) :
    Front ((k*a+s)*b) a b (F+b) (y*a+s*b) (n+(k*b+s*d)) := by
  obtain ⟨c,eq⟩ := Nat.exists_eq_add_of_le le
  have w : (k*a+s)*b=y*a+s*b+c*a := by
    calc
      _ = k*b*a+s*b := by ring
      _ = _ := by rw [eq]; ring
  have slide : y*a≤x*a+s*b := by
    have n1 := Nat.mul_le_mul_right a cost
    have n2 : (x+d*s)*a+s=x*a+s*b := by rw [side]; ring
    omega
  obtain ⟨fit,sep⟩ := row_geometry (F:=F) side slide w
  apply append base _ (by omega) fit sep
  · intro p hp
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact .inl ⟨dvd_mul_left _ _,dvd_refl _⟩
    · exact .inr ⟨dvd_mul_left _ _,dvd_mul_left _ _⟩
    · exact .inl ⟨dvd_mul_left _ _,dvd_refl _⟩
  · simp only [row,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Weight]
    rw [eq]
    ring

private def lap (x y z w F p q b : ℕ) : List Box :=
  [⟨0,F,x,p⟩,⟨x,F,w,p⟩,⟨x+w,F,z,q⟩,⟨x+w,F+q,z,b⟩,⟨x+z+w,F+1,y,p⟩]

private theorem lap_geometry {w p q : ℕ} (side : q+b=p+1) (width : W=x+z+w+y) :
    (∀ v ∈ lap x y z w F p q b,
        Under W (F+p) (x+w) v ∧ Over F (x+z+w) v) ∧
      (lap x y z w F p q b).Pairwise Apart := by
  constructor
  · simp [lap,Under,Over]
    all_goals omega
  · simp [lap,List.pairwise_cons,Apart]
    all_goals omega

private theorem move (side : b=d*a+1) (ap : 0<a)
    (base : Front ((k*a+s)*b) a b F (x*a+s*b) n)
    (le : x≤k*b) (diff : x=y+r*b) :
    Front ((k*a+s)*b) a b (F+a*b) (y*a+s*b) (n+((k*a+s)*b+r)) := by
  obtain ⟨c,eq⟩ := Nat.exists_eq_add_of_le le
  have db := Nat.mul_le_mul_left d (show 1≤a from ap)
  rw [mul_one] at db
  obtain ⟨h,hh⟩ := Nat.exists_eq_add_of_le (show d≤b by omega)
  have endY : h*a+b=a*b+1 := by
    calc
      _ = (d+h)*a+1 := by rw [side]; ring
      _ = _ := by rw [← hh];ring
  have endX : (k*a+s)*b=y*a+r*b*a+s*b+c*a := by
    calc
      _ = k*b*a+s*b := by ring
      _ = _ := by rw [eq,diff]; ring
  have ud : x*a+s*b=y*a+r*b*a+s*b := by rw [diff];ring
  rw [ud] at base
  obtain ⟨fit,sep⟩ := lap_geometry (F:=F) endY endX
  have hp := Nat.mul_pos ap (show 0<b by omega)
  apply append base _ (by omega) fit sep
  · intro v hv
    simp only [lap,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact .inl ⟨dvd_mul_left _ _,dvd_mul_left _ _⟩
    · exact .inr ⟨dvd_mul_left _ _,dvd_mul_right _ _⟩
    · exact .inr ⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) _,dvd_mul_left _ _⟩
    · exact .inl ⟨dvd_mul_left _ _,dvd_refl _⟩
    · exact .inl ⟨dvd_mul_left _ _,dvd_mul_left _ _⟩
  · simp only [lap,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Weight]
    calc
      _ = (y*a+s*b+c*a)*(a*b)+r*b*a*(h*a+b) := by ring
      _ = _ := by rw [endY,endX]; ring

private theorem cap (ap : 0<a) (bp : 0<b) (up : 0<u)
    (base : Front ((k*a+s)*b) a b F (k*b*a+s*b) n) :
    RealPacks ((k*a+s)*b) (F+u*a) a b (n+u*(k*a+s)) := by
  let W := (k*a+s)*b
  let t : Box := ⟨0,F,W,u*a⟩
  obtain ⟨L,al,fit,sep,cnt⟩ := base
  have width : W=k*b*a+s*b := by unfold W; ring
  have hp := Nat.mul_pos up ap
  have g : ∀ p ∈ L++[t], Aligned a b p := by
    intro p mem
    rcases List.mem_append.mp mem with l|r
    · exact al p l
    · obtain rfl := List.mem_singleton.mp r
      exact .inr ⟨dvd_mul_left _ _,dvd_mul_left _ _⟩
  have h : ∀ p ∈ L++[t], Within W (F+u*a) p := by
    intro p mem
    rcases List.mem_append.mp mem with l|r
    · have bnd := fit p l
      unfold Under at bnd
      exact ⟨bnd.1,by omega⟩
    · obtain rfl := List.mem_singleton.mp r
      simp [t,Within]
  have jn : (L++[t]).Pairwise Apart := by
    rw [List.pairwise_append]
    refine ⟨sep,by simp,?_⟩
    intro p mem q mq
    obtain rfl := List.mem_singleton.mp mq
    have bnd := fit p mem
    unfold Under at bnd
    dsimp [Apart,t]
    omega
  have cert := list_cert _ g h jn
  have size : ((L++[t]).map Weight).sum = (n+u*(k*a+s))*(a*b) := by
    rw [List.map_append,List.sum_append,cnt]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Weight,t,W]
    ring
  rw [size] at cert
  exact cert.sound ap bp

/-- Schedule i more ordinary steps. The distance remaining to the last
edge is k*b+r*b-x and z periods of height are still available. -/
private theorem finish (ap : 0<a) (side : b=d*a+1) (up : 0<u) (kp : 2≤k)
    (i : ℕ) (base : Front ((k*a+s)*b) a b F (x*a+s*b) n)
    (lim : x≤k*b) (reach : k*b+r*b≤x+i*(d*s))
    (budget : r≤z*(k-1)) (sm : d*s<b) :
    RealPacks ((k*a+s)*b) (F+i*b+z*(a*b)+u*a) a b
      (n+i*(k*b+s*d)+z*((k*a+s)*b)+r+u*(k*a+s)) := by
  have bp : 0<b := by omega
  induction i generalizing x n F r z with
  | zero =>
    rw [zero_mul,add_zero] at reach
    have le := Nat.le_mul_of_pos_right r bp
    have eq : x=k*b := by omega
    have rz : r=0 := by omega
    rw [eq] at base
    have top := cap ap bp (show 0<z*b+u by omega) base
    rw [rz,show F+0*b+z*(a*b)+u*a=F+(z*b+u)*a by ring,
        show n+0*(k*b+s*d)+z*((k*a+s)*b)+0+u*(k*a+s)
              = n+(z*b+u)*(k*a+s) by ring]
    exact top
  | succ i ih =>
    rw [Nat.succ_mul] at reach
    let y := min (k*b+r*b) (x+d*s)
    have pay : y≤x+d*s := min_le_right _ _
    have dist : k*b+r*b≤y+i*(d*s) := by unfold y; omega
    by_cases fit : y≤k*b
    · have next := ih (advance side base fit pay) fit dist budget
      rw [show F+(i+1)*b+z*(a*b)+u*a=F+b+i*b+z*(a*b)+u*a by ring,
          show n+(i+1)*(k*b+s*d)=n+(k*b+s*d)+i*(k*b+s*d) by ring]
      exact next
    have rp : 0<r := by
      have p : y≤k*b+r*b := min_le_left _ _
      by_contra! bad
      rw [show r=0 by omega,zero_mul,add_zero] at p
      omega
    obtain ⟨w,wz⟩ := Nat.exists_eq_add_of_le (show 1≤z by
      by_contra! bad
      rw [show z=0 by omega,zero_mul] at budget
      omega)
    let h := min (k-1) r
    have hold : h≤r := min_le_right _ _
    have step : 1≤h := by unfold h;omega
    have bh : b≤h*b := by simpa using Nat.mul_le_mul_right b step
    have xh : h*b≤x := by
      have p := Nat.mul_le_mul_right b (show h+1≤k by unfold h;omega)
      rw [Nat.succ_mul] at p
      omega
    obtain ⟨x',xp⟩ := Nat.exists_eq_add_of_le xh
    obtain ⟨y',yp⟩ := Nat.exists_eq_add_of_le (show h*b≤y by omega)
    obtain ⟨r',rp'⟩ := Nat.exists_eq_add_of_le hold
    have room : r'≤w*(k-1) := by
      rw [wz,Nat.add_mul,one_mul] at budget
      unfold h at rp'
      omega
    have open' : y'≤k*b := by omega
    have pay' : y'≤x'+d*s := by omega
    have dist' : k*b+r'*b≤y'+i*(d*s) := by
      rw [rp',Nat.add_mul] at dist
      omega
    have back := move side ap base lim (show x=x'+h*b by omega)
    have next := ih (advance side back open' pay') open' dist' room
    rw [wz,rp',
        show F+(i+1)*b+(1+w)*(a*b)+u*a=F+a*b+b+i*b+w*(a*b)+u*a by ring,
        show n+(i+1)*(k*b+s*d)+(1+w)*((k*a+s)*b)+(h+r')+u*(k*a+s)=
          n+((k*a+s)*b+h)+(k*b+s*d)+i*(k*b+s*d)+w*((k*a+s)*b)+r'+u*(k*a+s) by ring]
    exact next

/-- If k-1 positions for periods are available at each of l stages,
the floor of the area ratio is attainable. -/
theorem run {t l e m : ℕ} (ap : 0<a) (kp : 2≤k) (lp : 0<l)
    (er : e<a) (st : s<a) (side : b=d*a+1)
    (prod : s*t=m*a+e) (de : m≤d*e)
    (km : k≤m) (bound : m≤(k-1)*l+1) :
    RealPacks ((k*a+s)*b) ((l*a+t)*b) a b ((k*a+s)*(l*a+t)*b/a)
    := by
  obtain ⟨g,eg⟩ := Nat.exists_eq_add_of_le (show 1≤l from lp)
  obtain ⟨r,kr⟩ := Nat.exists_eq_add_of_le km
  have db : d<b := by
    have h := Nat.mul_le_mul_left d (show 1≤a from ap)
    rw [mul_one] at h
    omega
  obtain ⟨u,hdu⟩ := Nat.exists_eq_add_of_le db.le
  have up : 0<u := by omega
  have ready : Front ((k*a+s)*b) a b (d*a) (0*a+s*b) (k*b+s*d) := by
    rw [zero_mul,zero_add]
    exact init s k side
  have reach : k*b+r*b≤0+t*(d*s) := by
    rw [← Nat.add_mul,← kr,side,show t*(d*s)=d*(s*t) by ring,prod]
    ring_nf
    omega
  have budget : r≤g*(k-1) := by
    rw [eg,Nat.mul_add,mul_one,Nat.mul_comm (k-1)] at bound
    omega
  have sm : d*s<b := by have h := Nat.mul_le_mul_left d st.le;omega
  have p := finish ap side up kp t ready (Nat.zero_le _) reach budget sm
  let N := k*b+s*d+t*(k*b+s*d)+g*((k*a+s)*b)+r+u*(k*a+s)
  have closeH : d*a+t*b+g*(a*b)+u*a=(l*a+t)*b := by
    calc
      _ = (d+u)*a+t*b+g*(a*b) := by ring
      _ = _ := by rw [← hdu,eg];ring
  have eq : (k*a+s)*(l*a+t)*b=N*a+e := by
    suffices dh : (k*a+s)*(l*a+t)*b+d*(k*a+s)*a=N*a+e+d*(k*a+s)*a from
      Nat.add_right_cancel dh
    calc
      _ = (k*b+s*d+t*(k*b+s*d)+g*((k*a+s)*b)+r)*a+e+(d+u)*(k*a+s)*a := by
        rw [← hdu,eg,side]
        rw [kr] at prod
        ring_nf at prod ⊢
        omega
      _ = _ := by dsimp [N]; ring
  rw [closeH] at p
  have count : (k*a+s)*(l*a+t)*b/a=N := by
    rw [eq, Nat.add_comm, Nat.mul_comm N, Nat.add_mul_div_left _ _ ap, Nat.div_eq_of_lt er,zero_add]
  rw [count]
  exact p

/-- The full threshold in this order of the axes. t is the nonzero
height residue. With residue zero a single rectangular grid suffices. -/
theorem sharp {t l e : ℕ}
    (aa : 1<a) (kp : 0<k) (lp : 0<l) (dp : 0<d)
    (er : e<a) (st : s<a) (tp : 0<t) (tt : t<a) (side : b=d*a+1)
    (prod : s*t=m*a+e) (de : m≤d*e) (bound : m≤(k-1)*l+1) :
    RealPacks ((k*a+s)*b) ((l*a+t)*b) a b n ↔
      n≤(k*a+s)*(l*a+t)*b/a := by
  have ap : 0<a := by omega
  by_cases ge : m≤k
  · obtain ⟨c,ec⟩ := Nat.exists_eq_add_of_le ge
    rw [ec]
    exact StepRun.sharp ap lp tp side prod er de
  have level : 2≤k := by
    by_contra! h
    rw [show k-1=0 by omega,zero_mul] at bound
    omega
  constructor
  · intro pack
    cases k with
    | zero => omega
    | succ k =>
      cases l with
      | zero => omega
      | succ l =>
        exact (LongMultiples.interval aa st tt dp side).2 pack
  · exact restrict (run ap level lp er st side prod de (by omega) bound)

/-- A polynomial test for real placements under the indicated inequalities,
using a common divisor of the original lengths. -/
theorem original {t l e A B U V g : ℕ} (hg : 0<g) (hu : g ∣ U) (hv : g ∣ V)
    (width : A/g=(k*a+s)*b) (height : B/g=(l*a+t)*b) (short : U/g=a) (long : V/g=b)
    (aa : 1<a) (kp : 0<k) (lp : 0<l) (dp : 0<d)
    (er : e<a) (st : s<a) (tp : 0<t) (tt : t<a) (side : b=d*a+1)
    (prod : s*t=m*a+e) (de : m≤d*e) (bound : m≤(k-1)*l+1) :
    RealPacks A B U V n ↔ n≤(k*a+s)*(l*a+t)*b/a := by
  rw [normalize_factor hg hu hv,width,height,short,long]
  exact sharp aa kp lp dp er st tp tt side prod de bound

theorem example4658 (n : ℕ) : RealPacks 1911 1911 16 49 n ↔ n≤4658 := by
  exact sharp (a:=16) (b:=49) (k:=2) (l:=2) (d:=3) (s:=7) (t:=7) (e:=1) (m:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl rfl (by decide) (by decide)

#print axioms run
#print axioms sharp
#print axioms original
#print axioms example4658
end PalletLoading.Returns
