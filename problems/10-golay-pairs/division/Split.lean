import Words

/-! Exact integral division and the support tiling, starting from the
ordinary nonwrapping equations of Golay.lean. -/
namespace GolayDivision
open Finset
open scoped Pointwise
set_option maxHeartbeats 3000000
set_option Elab.async false
noncomputable section

def keep (n : ℕ) (x y : Golay.Row) (s : ℤ) (i : ℕ) :=
  x i=s*y (n-1-i)

instance (n : ℕ) (x y : Golay.Row) (s : ℤ) (i : ℕ) : Decidable (keep n x y s i) := by
  unfold keep; infer_instance

def part (n : ℕ) (x y : Golay.Row) (s : ℤ) (a : Golay.Row) : R :=
  word n (fun i => if keep n x y s i then a i else 0)

theorem part_at (n : ℕ) (x y : Golay.Row) (s : ℤ) (a : Golay.Row) (i : ℤ) :
    part n x y s a i =
     if i∈sites n ∧ keep n x y s i.toNat then a i.toNat else 0 := by
  simp [part,word_at,ite_and]

lemma part_info (n : ℕ) (x y : Golay.Row) (s : ℤ)
    {a : Golay.Row} (ha : Golay.binary n a) :
    ternary (part n x y s a) ∧
    (part n x y s a).support=(sites n).filter (fun i => keep n x y s i.toNat) := by
  constructor
  · intro i
    rw [part_at]
    split
    · next h =>
      have p:=mem_sites.mp h.1
      have:=ha i.toNat (by omega)
      omega
    · omega
  · ext i
    rw [Finsupp.mem_support_iff,part_at,mem_filter]
    split
    · next h =>
      have p:=mem_sites.mp h.1
      have:=ha i.toNat (by omega)
      exact iff_of_true (by omega) h
    · simp_all only [ne_eq, not_true_eq_false]

lemma sign_step {a b c d s : ℤ} (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1)
    (hc : c=1 ∨ c= -1) (hd : d=1 ∨ d= -1)
    (hs : s=1 ∨ s= -1) (h : a=b ↔ c≠d) :
    (a=s*d ↔ c≠s*b) ∧
    a=(if a=s*d then a else 0)-s*(if c=s*b then d else 0) ∧
    b=(if a=s*d then b else 0)+s*(if c=s*b then c else 0) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;>
    rcases hs with rfl|rfl <;> revert h <;> decide

def mono (n : ℕ) (s : ℤ) : R := AddMonoidAlgebra.single ((n:ℤ)-1) s

lemma mono_unit {s : ℤ} (hs : s=1 ∨ s= -1) (n : ℕ) :
    mono n s * rev (mono n s)=1 := by
  have v : rev (mono n s) = AddMonoidAlgebra.single (-((n:ℤ)-1)) s := by
    ext i; rw [rev_apply]
    change (Finsupp.single ((n:ℤ)-1) s : R) (-i)=
      (Finsupp.single (-((n:ℤ)-1)) s : R) i
    rw [Finsupp.single_apply,Finsupp.single_apply]
    split <;> split <;> first | rfl | omega
  rw [v,mono,AddMonoidAlgebra.single_mul_single,add_neg_cancel,
    show s*s=1 by rcases hs with rfl|rfl <;> decide,←AddMonoidAlgebra.one_def]

lemma reflected (s : ℤ) (n : ℕ) (v : R) (i : ℤ) :
    (rev v * mono n s) i=s*v ((n:ℤ)-1-i) := by
  rw [mul_comm,mono,AddMonoidAlgebra.single_mul_apply,rev_apply]
  congr 2
  omega

lemma part_factor {n : ℕ} (hn : 1<n) {x y : Golay.Row}
    (hx : Golay.binary n x) (hy : Golay.binary n y)
    (hc : Golay.complementary n x y) {s : ℤ} (hs : s=1 ∨ s= -1) :
    let u:=part n x y s x
    let v:=part n x y s y
    (∀ i<n, keep n x y s i ↔ ¬keep n x y s (n-1-i)) ∧
    word n x=model u v 1 (mono n s) ∧ word n y=mate u v 1 (mono n s) := by
  have local_id (i : ℕ) (hi : i<n) :=
    sign_step (hx i hi) (hy i hi) (hx (n-1-i) (by omega))
      (hy (n-1-i) (by omega)) hs (Golay.mirror_agreement n hn x y hx hy hc i hi)
  have coeff (i : ℤ) :
      word n x i=part n x y s x i-(rev (part n x y s y)*mono n s) i ∧
      word n y i=part n x y s y i+(rev (part n x y s x)*mono n s) i := by
    rw [word_at,word_at,reflected,reflected,part_at,part_at,part_at,part_at]
    by_cases hi : i∈sites n
    · have li:=mem_sites.mp hi
      have hj : (n:ℤ)-1-i∈sites n := by rw [mem_sites];omega
      simp only [hi,hj,true_and,if_true,keep,show ((n:ℤ)-1-i).toNat=n-1-i.toNat by omega,
        show n-1-(n-1-i.toNat)=i.toNat by omega]
      exact (local_id i.toNat (by omega)).2
    · have hj : (n:ℤ)-1-i∉sites n := by rw [mem_sites] at hi ⊢; omega
      simp only [hi,hj,false_and,if_false,mul_zero,add_zero,sub_zero,true_and]
  simp only [model,mate,mul_one]
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [keep,keep,show n-1-(n-1-i)=i by omega]
    exact (local_id i hi).1
  · ext i; exact (coeff i).1
  · ext i; exact (coeff i).2

lemma part_gram {n : ℕ} (hn : 1<n) {x y : Golay.Row}
    (hx : Golay.binary n x) (hy : Golay.binary n y)
    (hc : Golay.complementary n x y) {s : ℤ} (hs : s=1 ∨ s= -1) :
    let u:=part n x y s x
    let v:=part n x y s y
    u*rev u+v*rev v=(n:R) ∧ word n x*rev u+word n y*rev v=(n:R) ∧
    (n:R) ∣ word n x*v-word n y*u := by
  obtain ⟨_,fx,fy⟩:=part_factor hn hx hy hc hs
  let u:=part n x y s x
  let v:=part n x y s y
  have prod:=gram_word hx hy hc
  rw [fx,fy,normProduct,mono_unit hs,map_one,one_mul,Nat.cast_mul,Nat.cast_ofNat] at prod
  have gram : u*rev u+v*rev v=(n:R) := by
    apply scalar_cancel (by decide : 0 < (2:ℕ))
    rw [Nat.cast_ofNat,mul_comm (2:R)]
    rw [one_add_one_eq_two] at prod
    exact prod
  refine ⟨gram,?_, -mono n s,?_⟩
  · rw [fx,fy,←gram]
    unfold model mate
    ring
  · rw [fx,fy,←gram]
    unfold model mate
    ring

def orient (n : ℕ) (x y : Golay.Row) := x 0*y (n-1)

theorem orient_info {n : ℕ} (hn : 1<n) {x y : Golay.Row}
    (hx : Golay.binary n x) (hy : Golay.binary n y) :
    (orient n x y=1 ∨ orient n x y= -1) ∧ keep n x y (orient n x y) 0 := by
  unfold keep orient
  rw [Nat.sub_zero]
  rcases hx 0 (by omega) with e|e <;> rcases hy (n-1) (by omega) with g|g <;>
    rw [e,g] <;> decide

lemma unique_quotient {n : ℕ} (hn : 0<n) {u v e f a b : R}
    (gram : u*rev u+v*rev v=(n:R))
    (h : a=model u v e f ∧ b=mate u v e f) :
    ∀ j : R × R, (a=model u v j.1 j.2 ∧ b=mate u v j.1 j.2) → j=(e,f) := by
  have extract (r t : R) (he : a=model u v r t ∧ b=mate u v r t) :
      (n:R)*r=rev u*a+rev v*b ∧ (n:R)*t=u*b-v*a := by
    rw [←gram, he.1,he.2]
    unfold model mate
    constructor <;> ring
  intro j hj
  obtain ⟨x,y⟩ := extract j.1 j.2 hj
  obtain ⟨x',y'⟩ := extract _ _ h
  exact Prod.ext (scalar_cancel hn (x.trans x'.symm)) (scalar_cancel hn (y.trans y'.symm))

/-- The coefficientwise determinant criterion for arbitrary Laurent inputs.
The second quotient absorbs the shift of n-1 in the reversal convention. -/
theorem determinant {n : ℕ} (hn : 1<n) {x y : Golay.Row}
    (hx : Golay.binary n x) (hy : Golay.binary n y)
    (hc : Golay.complementary n x y) (a b : R) :
    let u:=part n x y (orient n x y) x
    let v:=part n x y (orient n x y) y
    (n:R) ∣ word n x*b-word n y*a ↔
      ∃! j : R × R, a=model u v j.1 j.2 ∧ b=mate u v j.1 j.2 := by
  obtain ⟨gram,proj,cross⟩:=part_gram hn hx hy hc (orient_info hn hx hy).1
  have hn' : 0<n := by omega
  rw [divide hn' (word_starter hn' hx) gram proj cross]
  constructor
  · rintro ⟨e,f,h⟩
    exact ⟨(e,f),h,unique_quotient hn' gram h⟩
  · rintro ⟨⟨e,f⟩,h,_⟩
    exact ⟨e,f,h⟩

theorem tiles {n l : ℕ} (hn : 1<n) {x y a b : Golay.Row}
    (hx : Golay.binary n x) (hy : Golay.binary n y)
    (hc : Golay.complementary n x y) (ha : Golay.binary l a) (hb : Golay.binary l b)
    (det : (n:R) ∣ word n x*word l b-word n y*word l a) :
    let s:=orient n x y
    let u:=part n x y s x
    let v:=part n x y s y
    0∈u.support ∧ u.support=v.support ∧
    (∀ i<n, (i:ℤ)∈u.support ↔ ((n-1-i:ℕ):ℤ)∉u.support) ∧
    ∃ e f : R, word l a=model u v e f ∧ word l b=mate u v e f ∧
      ternary e ∧ ternary f ∧
      sites l=(u.support+e.support) ∪ ((rev v).support+f.support) ∧
      exactSum u.support e.support (rev v).support f.support ∧
      2*l=n*(e.support.card+f.support.card) := by
  let s:=orient n x y
  obtain ⟨hs,h0⟩:=orient_info hn hx hy
  obtain ⟨tu,su⟩:=part_info n x y s hx
  obtain ⟨tv,sv⟩:=part_info n x y s hy
  obtain ⟨ta,sa⟩:=binary_word ha
  obtain ⟨tb,sb⟩:=binary_word hb
  have gram:=(part_gram hn hx hy hc hs).1
  obtain ⟨⟨e,f⟩,⟨fa,fb⟩,_⟩:=(determinant hn hx hy hc (word l a) (word l b)).mp det
  refine ⟨?_,su.trans sv.symm,?_,e,f,fa,fb,?_⟩
  · rw [su]
    exact mem_filter.mpr ⟨mem_sites.mpr (by omega),h0⟩
  · intro i hi
    rw [su,mem_filter,mem_filter]
    have e : (i:ℤ)∈sites n := mem_sites.mpr (by omega)
    have f : ((n-1-i:ℕ):ℤ)∈sites n := mem_sites.mpr (by omega)
    simp only [e,f,true_and,Int.toNat_natCast]
    exact (part_factor hn hx hy hc hs).1 i hi
  · have p:=packed (show 0<n by omega) tu tv (su.trans sv.symm)
      gram ta tb (sa.trans sb.symm) fa fb
    rw [sa, card_sites] at p
    exact p

#print axioms determinant
#print axioms tiles
end
end GolayDivision
