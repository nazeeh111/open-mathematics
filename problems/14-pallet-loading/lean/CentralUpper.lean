import CentralReader
import CentralLift
import PhaseCounts

/-! Necessary sample equations for a real packing at the area floor.
The equations use natural numbers throughout. Add 7 to the loss
of each ordinary sample to avoid signed minima. -/
namespace PalletLoading.Central.Columns
open Finset Lines Samples Phases

variable {Q d b V B T n W H x i : ℕ} {Z : Fin n → Box}

def j (d V B : ℕ) := 15*d+1-(B+d*V)
def a (d V B : ℕ) := 9*j d V B+2-V

theorem column (h : side d*V+19*B+T=roof d) :
    V≤14 ∧ V+a d V B=2+9*j d V B ∧ T=j d V B+2*a d V B ∧
    B+(9*d+1)*j d V B=13*d+1+d*a d V B := by
  have top : V≤14 := by
    by_contra! high
    have pos : 0<side d := by unfold side; omega
    have y : 15*side d ≤ side d*V := by
      rw [Nat.mul_comm 15]
      exact Nat.mul_le_mul_left _ high
    unfold roof at h
    omega
  have balance : 19*(B+d*V)+T+2*V=19*(15*d+1)+4 := by
    have eq : roof d=285*d+23 := by unfold roof side; omega
    rw [eq] at h
    unfold side at h
    linarith only [h]
  have small : B+d*V≤15*d+1 := by omega
  have eq : T+2*V=19*j d V B+4 := by
    have z : j d V B+(B+d*V)=15*d+1 := Nat.sub_add_cancel small
    omega
  have enough : V≤9*j d V B+2 := by omega
  have e : V+a d V B=2+9*j d V B := by unfold a; omega
  refine ⟨top,e,by omega,?_⟩
  have u : j d V B+(B+d*V)=15*d+1 := Nat.sub_add_cancel small
  linarith only [u,congrArg (fun k => d*k) e]

def ordinary (b i : ℕ) := if i<b-30 then 1 else 0
def special (b i : ℕ) := if i<b-30 then 0 else 1

theorem two (b i : ℕ) : ordinary b i+special b i=1 := by
  unfold ordinary special
  split <;> decide

theorem sizes (hd : 59≤b) :
    (∑ i ∈ range b, ordinary b i)=b-30 ∧ (∑ i ∈ range b, special b i)=30 := by
  have first : (∑ i ∈ range b, ordinary b i)=b-30 := by
    have s : (range b).filter (fun i => i<b-30) = range (b-30) := by
      ext i
      simp only [mem_filter,mem_range]
      omega
    unfold ordinary
    rw [← sum_filter,s]
    simp
  have e : (∑ i ∈ range b, (ordinary b i+special b i))=b := by simp [two]
  rw [sum_add_distrib,first] at e
  exact ⟨first,by omega⟩

theorem cardinal (h : Case d Q) (hi : i<side d) :
    (cols (wall d Q) (side d) i).card+special (side d) i=Q := by
  have wide := h.wide
  have big : 59≤side d := by have := h.size; unfold side; omega
  have form : wall d Q=(Q-1)*side d+(side d-30) := by
    have e : (Q-1)*side d+side d=Q*side d := by
      rw [← Nat.succ_mul,show (Q-1).succ=Q by omega]
    unfold wall
    omega
  have r : side d-30<side d := by omega
  have f := divide form r
  have m : wall d Q%side d=side d-30 := by
    have s := Nat.div_add_mod (wall d Q) (side d)
    rw [f,Nat.mul_comm (side d)] at s
    omega
  have eq := residue_count hi (wall d Q)
  rw [f,m] at eq
  unfold cols special
  split <;> split at eq <;> omega

def sample (d Q : ℕ) (f : ℕ→ℕ) (i : ℕ) :=
  ∑ x ∈ cols (wall d Q) (side d) i, f x

def loss (d Q : ℕ) (Z : Fin n → Box) := holes (missing Z (wall d Q) (roof d))
def J (d : ℕ) (Z : Fin n → Box) (x : ℕ) := j d (count Z x 19) (count Z x (side d))
def A (d : ℕ) (Z : Fin n → Box) (x : ℕ) := a d (count Z x 19) (count Z x (side d))

theorem counts (h : Case d Q) (g : Good Z (wall d Q) (roof d) 19 (side d))
    (hx : x<wall d Q) :
    count Z x 19≤14 ∧ count Z x 19+A d Z x=2+9*J d Z x ∧
    loss d Q Z x=J d Z x+2*A d Z x ∧
    count Z x (side d)+(9*d+1)*J d Z x=13*d+1+d*A d Z x := by
  have ne : 19≠side d := by have := h.size; unfold side; omega
  exact column (Phases.height g ne hx)

def Vsum (d Q : ℕ) (Z : Fin n → Box) := sample d Q (fun x => count Z x 19)
def Asum (d Q : ℕ) (Z : Fin n → Box) := sample d Q (A d Z)
def Jsum (d Q : ℕ) (Z : Fin n → Box) := sample d Q (J d Z)
def Tsum (d Q : ℕ) (Z : Fin n → Box) := sample d Q (loss d Q Z)

theorem sample_equations (h : Case d Q) (g : Good Z (wall d Q) (roof d) 19 (side d))
    (hi : i<side d) :
    Tsum d Q Z i = Jsum d Q Z i + 2*Asum d Q Z i ∧
    Vsum d Q Z i + Asum d Q Z i + 2*special (side d) i = 2*Q + 9*Jsum d Q Z i ∧
    (Tsum d Q Z i + 7*ordinary (side d) i) +
      side d*(Vsum d Q Z i + 15*special (side d) i) + 19*Lines.total Z (side d)
      = Q*roof d+7 := by
  let S := cols (wall d Q) (side d) i
  have inside (t) (ht : t∈S) : t<wall d Q := by
    have e := (axis_mem.mp (mem_filter.mp ht).1).2
    omega
  have first : (∑ t ∈ S, loss d Q Z t) =
      ∑ t ∈ S, (J d Z t+2*A d Z t) :=
    sum_congr rfl fun t ht => (counts h g (inside t ht)).2.2.1
  have second : (∑ t ∈ S, (count Z t 19+A d Z t)) =
      ∑ t ∈ S, (2+9*J d Z t) :=
    sum_congr rfl fun t ht => (counts h g (inside t ht)).2.1
  have ne : 19≠side d := by have := h.size; unfold side; omega
  have third : (∑ t ∈ S, (side d*count Z t 19+19*count Z t (side d)+loss d Q Z t)) =
      ∑ _t ∈ S, roof d :=
    sum_congr rfl fun t ht => Phases.height g ne (inside t ht)
  have exactB : (∑ t ∈ S, count Z t (side d))=Lines.total Z (side d) := g.count_total hi
  rw [sum_add_distrib,← mul_sum] at first
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at second
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,exactB,sum_const,smul_eq_mul] at third
  have card : S.card+special (side d) i=Q := cardinal h hi
  unfold Tsum Jsum Asum Vsum sample
  change _ ∧ ((∑ t ∈ S, count Z t 19)+ (∑ t ∈ S,A d Z t)+2*special (side d) i =
    2*Q+9*∑ t ∈ S,J d Z t) ∧ _
  refine ⟨first,by omega,?_⟩
  have dim : roof d+7=15*side d := by unfold roof side; omega
  have split := two (side d) i
  change ((∑ t ∈ S,loss d Q Z t)+7*ordinary (side d) i)+side d*
    ((∑ t ∈ S,count Z t 19)+15*special (side d) i)+19*Lines.total Z (side d)=Q*roof d+7
  linarith only [third,congrArg (fun z => z*roof d) card,
    congrArg (fun z => special (side d) i*z) dim,split]

theorem total_loss (h : Case d Q) (g : Good Z (wall d Q) (roof d) 19 (side d))
    (f : n=floorCount d Q) :
    (∑ i ∈ range (side d), Tsum d Q Z i)=5*side d+210 := by
  have high : 0<side d := by unfold side; omega
  have m := g.waste (f.symm ▸ h.area : wall d Q*roof d=n*(19*side d)+(5*side d+210))
  rw [← m]
  let S := missing Z (wall d Q) (roof d)
  have part (i : ℕ) : Tsum d Q Z i = ∑ z ∈ S, if z.1%side d=i then 1 else 0 := by
    unfold Tsum sample loss Phases.holes
    rw [sum_comm]
    refine sum_congr rfl fun z hz => ?_
    have hx := (mem_product.mp (mem_sdiff.mp hz).1).1
    change z.1 ∈ axis 0 (wall d Q) at hx
    rw [sum_ite_eq]
    simp [cols,res,hx]
  simp_rw [part]
  rw [sum_comm]
  change _=S.card
  simp [sum_ite_eq,Nat.mod_lt _ high]

#print axioms column
#print axioms cardinal
#print axioms counts
#print axioms sample_equations
#print axioms total_loss
end PalletLoading.Central.Columns

/-! At the area floor, any real packing has a sample table with
2u+v+m=5. The central-residue obstruction rules out certain path
systems indexed by those parameters. Extracting such a system from
the geometry remains a separate argument. -/
namespace PalletLoading.Central.Columns
open Finset Lines Samples

variable {d Q b u v m n : ℕ} {Z : Fin n → Box}

/-- Nonnegative sample data. D(i)=0 identifies clean samples. -/
structure Clean (d Q : ℕ) (Z : Fin n → Box) (u v m : ℕ) (D : ℕ → ℕ) : Prop where
  pos : 1≤v
  budget : 2*u+v+m=5
  defects : (∑ i ∈ range (side d),D i)=m
  ordinary_exists : ∃ i<side d, D i=0 ∧ ordinary (side d) i=1
  special_exists : ∃ i<side d, D i=0 ∧ special (side d) i=1
  ordinary_eq : ∀ i<side d, D i=0 → ordinary (side d) i=1 →
    Asum d Q Z i=u ∧ Jsum d Q Z i=v
  special_eq : ∀ i<side d, D i=0 → special (side d) i=1 →
    Asum d Q Z i=u+4 ∧ Jsum d Q Z i+1=v

private theorem clean_position (F D : ℕ→ℕ)
    (small : (∑ i ∈ range b,D i)<∑ i ∈ range b,F i)
    (binary : ∀ i,F i≤1) : ∃ i<b, D i=0 ∧ F i=1 := by
  by_contra! bad
  apply (not_le.mpr small)
  refine sum_le_sum (fun i hi => ?_)
  have lim := binary i
  have missing := bad i (mem_range.mp hi)
  omega

theorem samples (h : Case d Q) (g : Good Z (wall d Q) (roof d) 19 (side d))
    (f : n=floorCount d Q) :
    ∃ u v m D,Clean d Q Z u v m D := by
  let b := side d
  let P (i : ℕ) := Vsum d Q Z i+15*special b i
  let L (i : ℕ) := Tsum d Q Z i+7*ordinary b i
  have big : 59≤b := by have := h.size; unfold b side; omega
  have pos : 0<b := by omega
  obtain ⟨r,hr,maxr⟩ := exists_max_image (range b) P (⟨0,mem_range.mpr pos⟩)
  let D (i : ℕ) := P r-P i
  let m := ∑ i ∈ range b,D i
  have relation (i : ℕ) (hi : i<b) : L i=L r+b*D i := by
    have p : P i+D i=P r := Nat.add_sub_of_le (maxr i (mem_range.mpr hi))
    have estimate (j : ℕ) (hj : j<b) :
        L j+b*P j+19*Lines.total Z b=Q*roof d+7 := (sample_equations h g hj).2.2
    have e := estimate r (mem_range.mp hr)
    rw [← p,Nat.mul_add] at e
    have t := estimate i hi
    omega
  have both := sizes big
  have cost : L r+m=12 := by
    have left : (∑ i ∈ range b,L i)=12*b := by
      unfold L
      rw [sum_add_distrib,← mul_sum,both.1]
      have eq : (∑ i ∈ range b,Tsum d Q Z i)=5*b+210 := total_loss h g f
      omega
    have right : (∑ i ∈ range b,L i)=b*(L r+m) := by
      have eq : (∑ i ∈ range b,L i) = ∑ i ∈ range b,(L r+b*D i) :=
        sum_congr rfl fun i hi => relation i (mem_range.mp hi)
      rw [eq,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_range]
      exact (Nat.mul_add b (L r) m).symm
    exact Nat.eq_of_mul_eq_mul_left pos (right.symm.trans (left.trans (Nat.mul_comm _ _)))
  have one : ∃ i<b,D i=0 ∧ ordinary b i=1 :=
    clean_position (ordinary b) D (by rw [both.1]; change m<b-30; omega)
      (by intro i; unfold ordinary; split <;> decide)
  have twoS : ∃ i<b,D i=0 ∧ special b i=1 :=
    clean_position (special b) D (by rw [both.2]; change m<30; omega)
      (by intro i; unfold special; split <;> decide)
  obtain ⟨j,hj,cleanJ,oj⟩ := one
  let u := Asum d Q Z j
  let v := Jsum d Q Z j
  have base : 2*u+v+m=5 := by
    have rj := relation j hj
    rw [cleanJ,Nat.mul_zero,add_zero] at rj
    have ordinaryL : L j=v+2*u+7 := by
      unfold L
      rw [(sample_equations h g hj).1,oj,mul_one]
    omega
  have compare (i : ℕ) (hi : i<b) (clean : D i=0) :
      Asum d Q Z i=u+4*special b i ∧ Jsum d Q Z i+special b i=v := by
    have same (z : ℕ) (hz : z<b) (dz : D z=0) : L z=L r ∧ P z=P r := by
      have x := relation z hz
      rw [dz,Nat.mul_zero,add_zero] at x
      have le := maxr z (mem_range.mpr hz)
      unfold D at dz
      exact ⟨x,by omega⟩
    have e := (same i hi clean).1.trans (same j hj cleanJ).1.symm
    have fP := (same i hi clean).2.trans (same j hj cleanJ).2.symm
    have eq (z : ℕ) (hz : z<b) :
        Tsum d Q Z z=Jsum d Q Z z+2*Asum d Q Z z ∧
        Vsum d Q Z z+Asum d Q Z z+2*special b z=2*Q+9*Jsum d Q Z z :=
      ⟨(sample_equations h g hz).1,(sample_equations h g hz).2.1⟩
    have left := eq i hi
    have right := eq j hj
    have sums := two b i
    have sums' := two b j
    unfold L at e
    unfold P at fP
    unfold u v
    omega
  have vp : 1≤v := by
    obtain ⟨i,hi,ci,si⟩ := twoS
    have := (compare i hi ci).2
    omega
  refine ⟨u,v,m,D,vp,base,rfl,⟨j,hj,cleanJ,oj⟩,twoS,?_,?_⟩
  · intro i hi ci oi
    have c := compare i hi ci
    have e : special b i=0 := by
      have l : ordinary b i=1 := oi
      have z := two b i
      omega
    rw [e,mul_zero,add_zero,add_zero] at c
    exact c
  · intro i hi ci si
    have c := compare i hi ci
    have z : special b i=1 := si
    rw [z,mul_one] at c
    exact c

/-- At most one peak per column. The alternative proof when u=2
uses v=1, since then the special samples contain no peak. -/
theorem Clean.peaks {D : ℕ→ℕ} (s : Clean d Q Z u v m D)
    (h : Case d Q) (g : Good Z (wall d Q) (roof d) 19 (side d))
    {i x : ℕ} (hi : i<side d) (ci : D i=0)
    (hx : x∈cols (wall d Q) (side d) i) :
    J d Z x≤1 ∧ (J d Z x=1 → Asum d Q Z i≤5) := by
  have low : x<wall d Q := by
    have t := (axis_mem.mp (mem_filter.mp hx).1).2
    omega
  have a : A d Z x≤Asum d Q Z i :=
    single_le_sum (f:=A d Z) (fun _ _ => Nat.zero_le _) hx
  have j : J d Z x≤Jsum d Q Z i :=
    single_le_sum (f:=J d Z) (fun _ _ => Nat.zero_le _) hx
  have eq := counts h g low
  have cost := s.budget
  have pos := s.pos
  have split := two (side d) i
  rcases (show ordinary (side d) i=1 ∨ special (side d) i=1 by omega) with r|r
  · have := s.ordinary_eq i hi ci r
    omega
  · have := s.special_eq i hi ci r
    omega

/-- The aggregate supply estimate is incompatible with such walks.
This theorem does not assert that the geometry supplies the walks. -/
theorem Clean.no_paths {D : ℕ→ℕ} (s : Clean d Q Z u v m D)
    (hits : Fin (7-u*v) → ℕ) (paths : ∀ j,Lift.Complete d v m (hits j)) :
    8*(4-u)<∑ j,hits j :=
  Lift.obstruction s.budget.le s.pos hits paths

theorem necessary (h : Case d Q)
    (p : RealPacks (wall d Q) (roof d) 19 (side d) (floorCount d Q)) :
    ∃ (Z : Fin (floorCount d Q) → Box) (u v m : ℕ) (D : ℕ→ℕ),
      Good Z (wall d Q) (roof d) 19 (side d) ∧ Clean d Q Z u v m D := by
  obtain ⟨Z,g⟩ := integer_boxes p
  obtain ⟨u,v,m,D,s⟩ := samples h g rfl
  exact ⟨Z,u,v,m,D,g,s⟩

#print axioms samples
#print axioms Clean.peaks
#print axioms Clean.no_paths
#print axioms necessary
end PalletLoading.Central.Columns

/-! The prefix labels used in the eight-offset argument. We make the
comparison directly for any two clean peaks less than b apart.
The individual tiles may have arbitrary original real translations
before integralization. -/
namespace PalletLoading.Central.Columns
open Finset Lines Samples

variable {n b d Q u v m x y : ℕ} {Z : Fin n → Box} {D : ℕ→ℕ}

def horizontal (Z : Fin n → Box) (b x : ℕ) := count Z x b
def starts (Z : Fin n → Box) (b x : ℕ) :=
  ∑ i : Fin n, if (Z i).x≤x ∧ (Z i).w=b then (1:ℕ) else 0

def pref (b x : ℕ) (f : ℕ→ℕ) := ∑ j ∈ cols (x+1) b (x%b),f j

private theorem backward {t : ℕ} (lt : t<x+b) (same : t%b=x%b) : t≤x := by
  have low := Nat.div_add_mod t b
  have high := Nat.div_add_mod x b
  by_contra bad
  have le : x/b<t/b := by
    by_contra! e
    have := Nat.mul_le_mul_left b e
    omega
  have f := Nat.mul_le_mul_left b le
  rw [Nat.mul_succ] at f
  omega

private theorem one_box (p : Box) (x : ℕ) (hb : 0<b) :
    (∑ j ∈ cols (x+1) b (x%b), if j ∈ p.xs ∧ p.w=b then (1:ℕ) else 0) =
      if p.x≤x ∧ p.w=b then (1:ℕ) else 0 := by
  by_cases w : p.w=b
  · simp only [w,and_true]
    by_cases left : p.x≤x
    · have eq : (cols (x+1) b (x%b)).filter (fun j => j∈p.xs)=res b (x%b) p.xs := by
        ext t
        simp only [cols,res,mem_filter,Box.xs,w,axis_mem]
        constructor
        · intro h
          exact ⟨h.2,h.1.2⟩
        · intro h
          have le := backward (show t<x+b by omega) h.2
          exact ⟨⟨by omega,h.2⟩,h.1⟩
      rw [if_pos left,← sum_filter,eq,sum_const,smul_eq_mul,mul_one,Box.xs,w]
      exact one_hit _ _ _ (Nat.mod_lt _ hb)
    · rw [if_neg left]
      apply sum_eq_zero
      intro j hj
      have le := (axis_mem.mp (mem_filter.mp hj).1).2
      have no : j∉p.xs := by
        intro h
        have l := (axis_mem.mp h).1
        omega
      exact if_neg no
  · simp [w]

theorem start_identity (hb : 0<b) :
    pref b x (horizontal Z b)=starts Z b x := by
  unfold pref horizontal count starts
  rw [sum_comm]
  exact sum_congr rfl fun i _ => one_box (Z i) x hb

theorem start_limits (xy : x<y) (near : y<x+b) :
    starts Z b x≤starts Z b y ∧
    starts Z b y≤starts Z b x+horizontal Z b y ∧
    starts Z b x+horizontal Z b y≤starts Z b y+horizontal Z b x := by
  unfold starts horizontal count
  simp only [← sum_add_distrib]
  refine ⟨sum_le_sum (fun i _ => ?_),sum_le_sum (fun i _ => ?_),
    sum_le_sum (fun i _ => ?_)⟩
  all_goals try simp only [Box.xs,axis_mem]
  all_goals split_ifs <;> omega

theorem prefix_identity (h : Case d Q) (g : Good Z (wall d Q) (roof d) 19 (side d))
    (inside : x<wall d Q) :
    starts Z (side d) x+(9*d+1)*pref (side d) x (J d Z)=
      (x/side d+1)*(13*d+1)+d*pref (side d) x (A d Z) := by
  let b := side d
  let S := cols (x+1) b (x%b)
  have bp : 0<b := by unfold b side; omega
  have size : S.card=x/b+1 := by
    have e := residue_count (Nat.mod_lt x bp) (x+1)
    have r := Nat.mod_lt x bp
    have form : x=b*(x/b)+x%b := (Nat.div_add_mod x b).symm
    by_cases last : x%b+1=b
    · have rem : x+1=(x/b+1)*b := by rw [Nat.succ_mul,Nat.mul_comm (x/b)]; omega
      have q : (x+1)/b=x/b+1 := by rw [rem,Nat.mul_div_cancel _ bp]
      have m : (x+1)%b=0 := by
        have t := Nat.div_add_mod (x+1) b
        rw [q,Nat.mul_succ] at t
        omega
      rw [q,m,if_neg (by omega)] at e
      unfold S cols
      omega
    · have rem : x+1=(x/b)*b+(x%b+1) := by rw [Nat.mul_comm (x/b)]; omega
      have q := divide rem (by omega)
      have m : (x+1)%b=x%b+1 := by
        have s := Nat.div_add_mod (x+1) b
        rw [q] at s
        omega
      rw [q,m,if_pos (by omega)] at e
      unfold S cols
      omega
  have local_sum :
      (∑ t ∈ S,(horizontal Z b t+(9*d+1)*J d Z t))=
      ∑ t ∈ S,(13*d+1+d*A d Z t) := by
    apply sum_congr rfl
    intro t ht
    have le := (axis_mem.mp (mem_filter.mp ht).1).2
    exact (counts h g (show t<wall d Q by omega)).2.2.2
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,smul_eq_mul,size] at local_sum
  rw [← start_identity bp]
  exact local_sum

/-- The two bounds on changes of the number of starts force equality
of the changes of the sample ordinal and the period index. -/
theorem monotone_arithmetic {s t i j l r p q f g : ℕ} (pos : 0<d)
    (l0 : l≤r) (l1 : r≤l+1) (U : p≤5) (V : q≤5)
    (fp : f≤p) (gq : g≤q)
    (X : s+(9*d+1)*i=(l+1)*(13*d+1)+d*p)
    (Y : t+(9*d+1)*j=(r+1)*(13*d+1)+d*q)
    (low : s≤t) (high : t≤s+d*(4+g)) (gain : s+d*(4+g)≤t+d*(4+f)) :
    i+r=j+l ∧ 4*i+p≤4*j+q ∧ 4*i+(p-f)≤4*j+(q-g) := by
  have lower : i+r≤j+l := by
    by_contra! bad
    have a := Nat.mul_le_mul_left (9*d+1) bad
    have c := Nat.mul_le_mul_left d l0
    linarith only [X,Y,a,c,high,Nat.mul_le_mul_left d U,Nat.mul_le_mul_left d gq,Nat.zero_le d]
  have upper : j+l≤i+r := by
    by_contra! bad
    have a := Nat.mul_le_mul_left (9*d+1) bad
    have c := Nat.mul_le_mul_left d l1
    linarith only [X,Y,a,c,low,Nat.mul_le_mul_left d V,Nat.zero_le (d*p)]
  have e := le_antisymm lower upper
  have a := congrArg (fun k => k*(13*d+1)) e
  refine ⟨e,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ pos
    linarith only [X,Y,a,low]
  · have comp : 4*i+p+g≤4*j+q+f := by
      apply Nat.le_of_mul_le_mul_left _ pos
      linarith only [X,Y,a,gain]
    omega

private theorem clean_bounds (s : Clean d Q Z u v m D)
    (h : Case d Q) (g : Good Z (wall d Q) (roof d) 19 (side d))
    (inside : x<wall d Q) (clean : D (x%side d)=0) (peak : J d Z x=1) :
    A d Z x≤pref (side d) x (A d Z) ∧ pref (side d) x (A d Z)≤5 ∧
    horizontal Z (side d) x=d*(4+A d Z x) := by
  have hb : 0<side d := by unfold side; omega
  have hx : x∈cols (wall d Q) (side d) (x%side d) := by
    simp [cols,res,axis_mem,inside]
  have hi : x∈cols (x+1) (side d) (x%side d) := by simp [cols,res,axis_mem]
  have sub : cols (x+1) (side d) (x%side d) ⊆ cols (wall d Q) (side d) (x%side d) := by
    intro t ht
    simp only [cols,res,mem_filter,axis_mem] at ht ⊢
    omega
  have bound := (s.peaks h g (Nat.mod_lt _ hb) clean hx).2 peak
  have e := (counts h g inside).2.2.2
  rw [peak,mul_one] at e
  refine ⟨single_le_sum (f:=A d Z) (fun _ _ => Nat.zero_le _) hi,
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans bound,?_⟩
  unfold horizontal
  linarith only [e]

def upperLabel (Z : Fin n → Box) (d x : ℕ) :=
  4*pref (side d) x (J d Z)+pref (side d) x (A d Z)
def lowerLabel (Z : Fin n → Box) (d x : ℕ) :=
  4*pref (side d) x (J d Z)+(pref (side d) x (A d Z)-A d Z x)

/-- Our labels are shifted up by four throughout.
Consecutive clean peaks in a block are a special case. -/
theorem Clean.monotone (s : Clean d Q Z u v m D)
    (h : Case d Q) (g : Good Z (wall d Q) (roof d) 19 (side d))
    (inside : y<wall d Q) (lt : x<y) (near : y<x+side d)
    (cleanX : D (x%side d)=0) (cleanY : D (y%side d)=0)
    (peakX : J d Z x=1) (peakY : J d Z y=1) :
    upperLabel Z d x≤upperLabel Z d y ∧ lowerLabel Z d x≤lowerLabel Z d y := by
  obtain ⟨f,p,ex⟩ := clean_bounds s h g (lt.trans inside) cleanX peakX
  obtain ⟨k,q,ey⟩ := clean_bounds s h g inside cleanY peakY
  have t := start_limits (Z:=Z) lt near
  rw [ex,ey] at t
  have pos := h.size
  have hb : 0<side d := by unfold side; omega
  have next : y/side d≤x/side d+1 := by
    have z : y/side d≤(x+side d)/side d := Nat.div_le_div_right near.le
    rwa [Nat.add_div_right _ hb] at z
  exact (monotone_arithmetic (by omega : 0<d)
    (Nat.div_le_div_right lt.le) next p q f k (prefix_identity h g (lt.trans inside))
    (prefix_identity h g inside) t.1 t.2.1 t.2.2).2

#print axioms Clean.monotone
#print axioms start_identity
#print axioms start_limits
#print axioms prefix_identity
#print axioms monotone_arithmetic
end PalletLoading.Central.Columns
