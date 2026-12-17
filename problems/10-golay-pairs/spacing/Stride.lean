import MirrorClasses

/-! Both orientations of a disjoint split have the same time axis
as the original interval. In spacing two the two ways to place the
rows give an actual shorter pair by taking even lags. -/
namespace GolaySpacing
open GolayDivision GolayShort GolayDual Finset
set_option maxHeartbeats 7000000
set_option Elab.async false
noncomputable section

variable {n m d e : ℕ} {x y : Golay.Row} {G : Data d e} {u h s : ℤ}

lemma axial (hn : 0<n) (hy : Golay.binary n y) (rhs : Endpoints n x y u G) :
    G.t=mono n u := by
  have l : G.t * rev (word n y)=mono n u * rev (word n y) := by
    rw [←rhs.newSecond,←rhs.second]
    simp only [Data.D,Data.J,Data.C,Data.E,Data.U,Data.V,map_sub,map_add,map_mul,double_rev]
    calc
      _ = G.t*rev (G.a-G.b)+(G.a+G.b)*(G.t*rev G.t) := by rw [map_sub];ring
      _ = _ := by rw [G.unit,map_sub];ring
  have f : ((0:ℕ):R) ∣ word n y*(rev G.t-rev (mono n u)) := by
    have a:=congrArg rev l
    rw [map_mul,map_mul,double_rev] at a
    rw [mul_comm,sub_mul,a,sub_self]
    exact dvd_zero _
  have q:=cancel_head (n:=0) (word_starter hn hy) f
  rw [Nat.cast_zero,zero_dvd_iff,sub_eq_zero] at q
  simpa using congrArg rev q

lemma identify (hn : 1<n) (hx : Golay.binary n x) (hy : Golay.binary n y)
    (hc : Golay.complementary n x y) (hu : u=1 ∨ u= -1)
    (rhs : Endpoints n x y u G) :
    G.U=part n x y u x ∧ G.V=part n x y u y := by
  let a:=part n x y u x
  let b:=part n x y u y
  let t:=mono n u
  have e : t*rev t=1:=mono_unit hu n
  have s:=part_factor hn hx hy hc hu
  have l : word n x=a-rev b*t := by
    simpa only [model,mul_one] using s.2.1
  have k : word n y=b+rev a*t := by
    simpa only [mate,mul_one] using s.2.2
  have q : word n x+t*rev (word n y)=2*a := by
    rw [l,k,map_add,map_mul,double_rev]
    calc
      _=a+a*(t*rev t) := by ring
      _=_ := by rw [e];ring
  have first : G.U=a := by
    apply scalar_cancel (n:=2) (by decide)
    rw [Nat.cast_ofNat,←q,show t=mono n u by rfl,←rhs.newSecond,←rhs.first]
    unfold Data.D Data.J Data.U Data.C Data.E Data.V
    rw [axial (by omega) hy rhs,map_sub]
    ring
  refine ⟨first,?_⟩
  have y' : word n y=G.V+rev G.U*t := by
    rw [←rhs.second,show t=G.t from (axial (by omega) hy rhs).symm]
    simp only [Data.C,Data.E,Data.U,Data.V,map_add];ring
  rw [first,k] at y'
  exact (add_right_cancel y').symm

lemma inside (hn : 1<n) (hx : Golay.binary n x) (hy : Golay.binary n y)
    (hc : Golay.complementary n x y) (hu : u=1 ∨ u= -1)
    (rhs : Endpoints n x y u G) :
    G.a.support ⊆ sites n ∧ G.b.support ⊆ sites n := by
  obtain ⟨a,b⟩:=identify hn hx hy hc hu rhs
  have off (i : ℤ) (hi : i∉sites n) : G.a i=0 ∧ G.b i=0 := by
    have qa:=congrArg (fun p:R=>p i) a
    have qb:=congrArg (fun p:R=>p i) b
    change G.a i+G.b i=part n x y u x i at qa
    change G.a i-G.b i=part n x y u y i at qb
    simp only [part_at,hi,false_and,if_false] at qa qb
    omega
  constructor
  · intro i hi
    by_contra no
    exact Finsupp.mem_support_iff.mp hi (off i no).1
  · intro i hi
    by_contra no
    exact Finsupp.mem_support_iff.mp hi (off i no).2

def readRow (a : R) (j : ℤ) : Golay.Row := fun i => a (j+2*i)

def stride (m : ℕ) (a : R) (j : ℤ) : Prop :=
  a.support ⊆ (range m).image (fun i:ℕ=>j+2*(i:ℤ)) ∧
  Golay.binary m (readRow a j)

lemma stride_of_sign {a : R} {j : ℤ} (ins : a.support ⊆ sites (2*m))
    (o : oneClass 2 j a) (sg : ∀ i∈sites (2*m), 2 ∣ i-j → a i=1 ∨ a i= -1) :
    stride m a (j%2) := by
  constructor
  · intro i hi
    have h:=mem_sites.mp (ins hi)
    have d:=o _ hi
    apply mem_image.mpr
    refine ⟨(i/2).toNat,mem_range.mpr (by omega),by omega⟩
  · intro i hi
    unfold readRow
    exact sg _ (mem_sites.mpr (by omega)) (by omega)

lemma stride_corr {a : R} {j : ℤ} (u : stride m a j) (k : ℕ) :
    (rev a*a) (2*(k:ℤ))=Golay.corr m k (readRow a j) := by
  rw [sumOn a a _ _ u.1, sum_image (by intro i _ l _ eq;omega)]
  rw [←LengthModulus.bridge]
  unfold GapFold.corr readRow
  rw [←sum_subset (s₁:=range (m-k)) (s₂:=range m)
       (range_mono (Nat.sub_le m k)) (f:=fun i : ℕ =>
         a (j+2*i)*a (2*(k:ℤ)+(j+2*i))) ?_]
  · apply sum_congr rfl
    intro i _
    rw [show 2*(k:ℤ)+(j+2*i)=j+2*((i+k:ℕ):ℤ) by omega]
  · intro i _ no
    rw [mem_range] at no
    have z : a (2*(k:ℤ)+(j+2*i))=0 := by
      by_contra v
      obtain ⟨l,hl,r⟩:=mem_image.mp (u.1 (Finsupp.mem_support_iff.mpr v))
      rw [mem_range] at hl
      omega
    exact mul_eq_zero_of_right _ z

lemma smaller {a b : R} {i j : ℤ} (ha : stride m a i) (hb : stride m b j)
    (r : gram a b=((2*m:ℕ):R)) :
    ∃ x y, Golay.binary m x ∧ Golay.binary m y ∧ Golay.complementary m x y := by
  refine ⟨_,_,ha.2,hb.2,?_⟩
  intro k hk _
  rw [←stride_corr ha,←stride_corr hb,mul_comm (rev a),mul_comm (rev b)]
  change gram a b (2*(k:ℤ))=0
  rw [r,AddMonoidAlgebra.natCast_def,AddMonoidAlgebra.single_apply,if_neg (by omega)]

#print axioms axial
#print axioms identify
#print axioms smaller
end
end GolaySpacing
