import OddEnergy

/-! The signed fold at a last nonzero coefficient, directly in the
Laurent ring. -/
namespace GolayShort
open GolayDivision Finset
open scoped Pointwise
set_option maxHeartbeats 3500000
set_option Elab.async false
noncomputable section


def bin (k s : ℤ) : R := 1+atom k s

lemma atom_sub (i a b : ℤ) : atom i (a-b) = atom i a-atom i b := by
  ext j
  change atom i (a-b) j=atom i a j-atom i b j
  simp only [atom_at]; split <;> ring

lemma neg_atom (i a : ℤ) : -atom i a=atom i (-a) := by
  ext j
  change -atom i a j=atom i (-a) j
  simp only [atom_at]; split <;> ring

lemma bin_mul (k s : ℤ) (a : R) (i : ℤ) :
    (bin k s * a) i=a i+s*a (i-k) := by
  rw [bin,add_mul,one_mul]
  change a i+(atom k s * a) i=_
  rw [AddMonoidAlgebra.single_mul_apply,show -k+i=i-k by omega]

lemma bin_starter {k : ℤ} (hk : 0<k) (s : ℤ) : starter (bin k s) := by
  have eq (i : ℤ) : bin k s i=(if (0:ℤ)=i then 1 else 0)+(if k=i then s else 0) := by
    rw [bin,AddMonoidAlgebra.one_def]
    change atom 0 1 i+atom k s i=_
    rw [atom_at,atom_at]
  constructor
  · rw [eq,if_pos rfl,if_neg (by omega)]; omega
  · intro i hi
    rw [Finsupp.mem_support_iff,eq] at hi
    by_contra h;rw [if_neg (by omega),if_neg (by omega)] at hi; omega

lemma flip_bin {s : ℤ} (hs : s=1 ∨ s= -1) (k : ℤ) :
    bin k s ∣ rev (bin k s) := by
  refine ⟨atom (-k) s,?_⟩
  rw [bin,map_add,map_one,flip_atom,add_mul,one_mul,
    AddMonoidAlgebra.single_mul_single,add_neg_cancel,
    show s*s=1 by rcases hs with rfl|rfl <;> decide,
    ←AddMonoidAlgebra.one_def,add_comm]

lemma small_atom {k s : ℤ} (hk : 0<k) (hs : s=1 ∨ s= -1)
    (i a : ℤ) :
    ∃ r : R, (∀ j∈r.support, 0≤j ∧ j<k) ∧ bin k s ∣ atom i a-r := by
  by_cases low : i<0
  · obtain ⟨r,hr,dr⟩:=small_atom hk hs (k+i) (-(s*a))
    refine ⟨r,hr,?_⟩
    have cut : bin k s ∣ atom i a-atom (k+i) (-(s*a)) := by
      refine ⟨atom i a,?_⟩
      rw [bin,add_mul,one_mul,AddMonoidAlgebra.single_mul_single,sub_eq_add_neg,
        neg_atom,neg_neg]
    simpa only [sub_add_sub_cancel] using dvd_add cut dr
  by_cases high : k≤i
  · obtain ⟨r,hr,dr⟩:=small_atom hk hs (i-k) (-(s*a))
    refine ⟨r,hr,?_⟩
    have cut : bin k s ∣ atom i a-atom (i-k) (-(s*a)) := by
      refine ⟨atom (i-k) (s*a),?_⟩
      rw [bin,add_mul,one_mul,AddMonoidAlgebra.single_mul_single,
        show k+(i-k)=i by omega,show s*(s*a)=a by rcases hs with rfl|rfl <;> ring,
        sub_eq_add_neg,neg_atom,neg_neg,add_comm]
    simpa only [sub_add_sub_cancel] using dvd_add cut dr
  refine ⟨atom i a,?_,by rw [sub_self];exact dvd_zero _⟩
  intro j hj
  rw [Finsupp.mem_support_iff,atom_at] at hj
  by_cases e:i=j
  · omega
  · simp [e] at hj
termination_by (-i).toNat+(i-k+1).toNat
decreasing_by all_goals omega

theorem small {k s : ℤ} (hk : 0<k) (hs : s=1 ∨ s= -1)
    (x : R) :
    ∃ r : R, (∀ j∈r.support, 0≤j ∧ j<k) ∧ bin k s ∣ x-r := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0,by simp,by simp⟩
  | add a b ha hb =>
    obtain ⟨u,hu,du⟩:=ha
    obtain ⟨v,hv,dv⟩:=hb
    refine ⟨u+v,?_,?_⟩
    · intro j hj
      rcases mem_union.mp (Finsupp.support_add hj) with h|h
      · exact hu j h
      · exact hv j h
    · have combine (x y : R) (x1 : bin k s ∣ x-u) (y1 : bin k s ∣ y-v) :
          bin k s ∣ x+y-(u+v) := by
        rw [show x+y-(u+v)=(x-u)+(y-v) by ring]
        exact dvd_add x1 y1
      exact combine a b du dv
  | single i a => exact small_atom hk hs i a

lemma middle_zero {k s : ℤ} (hk : 0<k) (hs : s=1 ∨ s= -1)
    {x : R} (cut : bin k s ∣ x)
    (short : ∀ i : ℤ, i≤ -k ∨ k≤i → x i=0) : x 0=0 := by
  obtain ⟨v,rfl⟩:=cut
  rw [bin_mul,zero_sub]
  by_cases h : v.support.Nonempty
  · let a:=v.support.min' h
    let b:=v.support.max' h
    have lower (i : ℤ) (hi : i<a) : v i=0 := by
      by_contra ne
      exact (not_le.mpr hi) (min'_le _ _ (Finsupp.mem_support_iff.mpr ne))
    have upper (i : ℤ) (hi : b<i) : v i=0 := by
      by_contra ne
      exact (not_le.mpr hi) (le_max' _ _ (Finsupp.mem_support_iff.mpr ne))
    have la : -k<a := by
      apply lt_of_not_ge
      intro bad
      have z:=short a (Or.inl (by omega))
      rw [bin_mul,lower (a-k) (by omega),mul_zero,add_zero] at z
      exact Finsupp.mem_support_iff.mp (min'_mem _ h) z
    have ub : b<0 := by
      apply lt_of_not_ge
      intro bad
      have z:=short (b+k) (Or.inr (by omega))
      rw [bin_mul,upper (b+k) (by omega),zero_add,add_sub_cancel_right] at z
      exact Finsupp.mem_support_iff.mp (max'_mem _ h)
        ((mul_eq_zero.mp z).resolve_left (by omega))
    rw [upper _ ub,lower _ la,mul_zero,add_zero]
  · have nz (i : ℤ) : v i=0 := by
      apply Classical.byContradiction
      intro ne
      exact h ⟨i,Finsupp.mem_support_iff.mpr ne⟩
    rw [nz,nz,mul_zero,add_zero]

lemma short_lag {k : ℤ} {x : R}
    (hx : ∀ j∈x.support, 0≤j ∧ j<k)
    (i : ℤ) (hi : i≤ -k ∨ k≤i) : (x*rev x) i=0 := by
  rw [mul_comm,revDot]
  refine sum_eq_zero fun j hj => ?_
  have t:=hx j hj
  have z : x (i+j)=0 := by
    by_contra bad
    have := hx _ (Finsupp.mem_support_iff.mpr bad)
    omega
  rw [z,mul_zero]

lemma gram_cut {k s : ℤ} (hs : s=1 ∨ s= -1)
    {x y : R} (h : bin k s ∣ x-y) :
    bin k s ∣ x*rev x-y*rev y := by
  have v : rev (bin k s) ∣ rev (x-y) := map_dvd rev h
  rw [map_sub] at v
  rw [show x*rev x-y*rev y=(x-y)*rev x+y*(rev x-rev y) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right ((flip_bin hs k).trans v) _)

lemma bin_norm (k s : ℤ) (hs : s=1 ∨ s= -1) (x : R) (i : ℤ) :
    (bin k s * rev (bin k s) * x) i=2*x i+s*(x (i-k)+x (i+k)) := by
  rw [mul_assoc,bin_mul,bin,map_add,map_one,flip_atom,
    show (1+atom (-k) s) = bin (-k) s by rfl,bin_mul,bin_mul]
  rw [show i- -k=i+k by omega, show i-k- -k=i by omega]
  rcases hs with rfl|rfl <;> ring

lemma gram_flip (a b : R) (i : ℤ) : gram a b (-i)=gram a b i := by
  rw [←rev_apply,rev_gram]

lemma mass_zero {a b : R} (h : mass a b ≤ 0) : a=0 ∧ b=0 := by
  have u:=card_energy a
  have v:=card_energy b
  unfold mass at h
  constructor
  · exact Finsupp.support_eq_empty.mp (card_eq_zero.mp (by omega))
  · exact Finsupp.support_eq_empty.mp (card_eq_zero.mp (by omega))

lemma zero_fold {a b : R} {k s : ℤ} (hk : 0<k) (hs : s=1 ∨ s= -1)
    (top : ∀ i : ℤ,k<i → gram a b i=0)
    (size : mass a b ≤ 2*(s*gram a b k)) : bin k s ∣ a ∧ bin k s ∣ b := by
  obtain ⟨u,hu,du⟩:=small hk hs a
  obtain ⟨v,hv,dv⟩:=small hk hs b
  let c:=gram a b k
  let w:=bin k s*rev (bin k s)*atom 0 (s*c)
  let x:=gram a b-gram u v-w
  have dvx : bin k s ∣ x := by
    have d:=dvd_add (gram_cut hs du) (gram_cut hs dv)
    apply dvd_sub _ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    rw [gram,gram,show a*rev a+b*rev b-(u*rev u+v*rev v)=
       (a*rev a-u*rev u)+(b*rev b-v*rev v) by ring]
    exact d
  have coeff (i : ℤ) :
      x i=gram a b i-((u*rev u) i+(v*rev v) i)-
      (2*atom 0 (s*c) i+s*(atom 0 (s*c) (i-k)+atom 0 (s*c) (i+k))) := by
    change gram a b i-((u*rev u) i+(v*rev v) i)-w i=_
    rw [show w i=_ from bin_norm k s hs _ i]
  have outside (i : ℤ) (hi : i≤ -k ∨ k≤i) : x i=0 := by
    rw [coeff,short_lag hu i hi,short_lag hv i hi,atom_at,atom_at,atom_at,if_neg (by omega)]
    rcases hi with lo|hi
    · rw [if_neg (by omega : (0:ℤ)≠i-k),←gram_flip a b i]
      by_cases h : i= -k
      · subst i;rw [neg_neg,if_pos (by omega)]
        change c-_-_=_
        rcases hs with rfl|rfl <;> ring
      · rw [if_neg (by omega),top (-i) (by omega)];ring
    · rw [if_neg (by omega : (0:ℤ)≠i+k)]
      by_cases h : i=k
      · subst i;rw [if_pos (by omega)]
        change c-_-_=_
        rcases hs with rfl|rfl <;> ring
      · rw [if_neg (by omega),top i (by omega)];ring
  have e:=middle_zero hk hs dvx outside
  rw [coeff,atom_at,atom_at,atom_at,if_pos rfl,if_neg (by omega),if_neg (by omega)] at e
  change mass a b-mass u v-(2*(s*gram a b k)+s*(0+0))=0 at e
  obtain ⟨rfl,rfl⟩:=mass_zero (a:=u) (b:=v) (by linarith)
  rw [sub_zero] at du dv
  exact ⟨du,dv⟩

lemma quotient_mass {a b u v : R} {k s : ℤ} (hk : 0<k) (hs : s=1 ∨ s= -1)
    (top : ∀ i : ℤ,k<i → gram a b i=0)
    (hu : a=bin k s*u) (hv : b=bin k s*v) : mass a b=2*mass u v := by
  have coeff (i : ℤ) : gram a b i=
      2*gram u v i+s*(gram u v (i-k)+gram u v (i+k)) := by
    rw [←bin_norm k s hs,hu,hv]
    apply congrArg (fun x : R => x i)
    simp only [gram,map_mul];ring
  have pos (j : ℤ) (hj : 0<j) : gram u v j=0 := by
    by_contra bad
    have ne : (gram u v).support.Nonempty := ⟨j,Finsupp.mem_support_iff.mpr bad⟩
    let m:=(gram u v).support.max' ne
    have le : j≤m:=le_max' _ _ (Finsupp.mem_support_iff.mpr bad)
    have z (t : ℤ) (ht : m<t) : gram u v t=0 := by
      apply Classical.byContradiction
      intro h
      exact not_le.mpr ht (le_max' _ _ (Finsupp.mem_support_iff.mpr h))
    have e:=top (m+k) (by omega)
    rw [coeff,z (m+k) (by omega),add_sub_cancel_right,z (m+k+k) (by omega),
      add_zero,mul_zero,zero_add] at e
    exact Finsupp.mem_support_iff.mp (max'_mem _ ne) ((mul_eq_zero.mp e).resolve_left (by omega))
  have p:=coeff 0
  rw [zero_sub,zero_add,gram_flip,pos k hk,add_zero,mul_zero,add_zero] at p
  exact p

variable {f : Frame} {a b : R}

lemma no_last (h : good f a b) (m : mass a b=2*f.d)
    {k : ℤ} (hk : 0<k) (ne : gram a b k≠0)
    (top : ∀ i : ℤ,k<i → gram a b i=0) : False := by
  have dvd:=(dvd_iff f.d _).mp (norm_dvd h) k
  obtain ⟨v,hv⟩:=dvd
  have nv : v≠0 := by intro e; rw [e,mul_zero] at hv; contradiction
  obtain ⟨s,hs,low⟩ : ∃ s : ℤ, (s=1 ∨ s= -1) ∧ mass a b ≤ 2*(s*gram a b k) := by
    rcases lt_or_gt_of_ne nv with l|g
    · refine ⟨-1,Or.inr rfl,?_⟩
      rw [m,hv]
      nlinarith [mul_nonneg f.positive.le (show 0≤ -v-1 by omega)]
    · refine ⟨1,Or.inl rfl,?_⟩
      rw [m,hv]
      nlinarith [mul_nonneg f.positive.le (show 0≤ v-1 by omega)]
  obtain ⟨⟨u,hu⟩,⟨w,hw⟩⟩:=zero_fold hk hs top low
  have cancel : good f u w := by
    apply cancel_head (bin_starter hk s)
    rw [show bin k s * (f.X*w-f.Y*u)=f.X*b-f.Y*a by rw [hu,hw];ring]
    exact h
  have e:=quotient_mass hk hs top hu hw
  have m' : mass u w=f.d := by omega
  have z:=odd_mass cancel (by have:=f.odd;omega)
  nlinarith [show (2:ℤ)≤f.d by have:=f.hd;omega]

theorem minimal_norm (h : good f a b) (m : mass a b=2*f.d) :
    gram a b = ((2*f.d:ℕ):R) := by
  have pos (i : ℤ) (hi : 0<i) : gram a b i=0 := by
    apply Classical.byContradiction
    intro ni
    have ne : (gram a b).support.Nonempty := ⟨i,Finsupp.mem_support_iff.mpr ni⟩
    let k:=(gram a b).support.max' ne
    have ik : i≤k:=le_max' _ _ (Finsupp.mem_support_iff.mpr ni)
    apply no_last h m (k:=k) (by omega) (Finsupp.mem_support_iff.mp (max'_mem _ ne))
    intro j hj
    apply Classical.byContradiction
    intro bad
    exact not_le.mpr hj (le_max' _ _ (Finsupp.mem_support_iff.mpr bad))
  ext i
  rw [AddMonoidAlgebra.natCast_def,AddMonoidAlgebra.single_apply]
  rcases lt_trichotomy i 0 with neg|z|p
  · rw [←gram_flip,pos (-i) (by omega),if_neg (by omega)]
  · subst i; rw [gram_zero,m,if_pos rfl,Nat.cast_mul,Nat.cast_ofNat]
  · rw [pos i p,if_neg (by omega)]

#print axioms minimal_norm
end
end GolayShort
