import SupportRays

/-! A sign-preserving vertex for one strict linear comparison.
In all weak comparisons the coefficients of the first two variables
have the same sign, allowing zeros. Thus the last coordinate of a
vertex is a two-by-two determinant bounded by A times B. -/

namespace PalletLoading.Support.Vertex
open Finset Rays

private abbrev V := ℤ × ℤ × ℤ

private def dot (a p : V) := a.1*p.1 + a.2.1*p.2.1 + a.2.2*p.2.2
private def mass (p : V) := p.1+p.2.1+p.2.2
private def box (A B C : ℤ) (a : V) :=
  Bounded A a.1 ∧ Bounded B a.2.1 ∧ Bounded C a.2.2 ∧ 0≤a.1*a.2.1
private def point (p : V) := 0≤p.1 ∧ 0≤p.2.1 ∧ 0≤p.2.2 ∧ 0<mass p
private def along (p d a : V) : V :=
  (-dot a d*p.1 + dot a p*d.1, -dot a d*p.2.1 + dot a p*d.2.1,
    -dot a d*p.2.2 + dot a p*d.2.2)
private def weak (A B C : ℤ) (p q : V) : Prop :=
  ∀ a, box A B C a → 0≤dot a p → 0≤dot a q
private def reduceTo (A B C : ℤ) (p f : V) : Prop :=
  ∃ v, v.2.2≤A*B ∧ weak A B C p v ∧ 0<dot f v

variable {A B C : ℤ} {p d a f : V}

private theorem linear (p d a b : V) :
    dot b (along p d a) = -dot a d*dot b p + dot a p*dot b d := by
  unfold along dot
  ring

private theorem total (p d a : V) :
    mass (along p d a) = -dot a d*mass p + dot a p*mass d := by
  unfold along mass
  ring

private theorem opposite (a d : V) : dot a (-d) = -dot a d := by
  change a.1*(-d.1)+a.2.1*(-d.2.1)+a.2.2*(-d.2.2) = _
  unfold dot
  ring

/-- A finite minimum of forward distances gives a normal a which
becomes tight before any weak inequality is lost. -/
private theorem endpoint (ha : 1≤A) (hb : 1≤B) (hc : 1≤C) (hp : point p) (zero : mass d=0) (ne : d≠0) :
    ∃ a, box A B C a ∧ 0≤dot a p ∧ dot a d<0 ∧ point (along p d a) ∧
      ∀ b, box A B C b → 0≤dot b p → 0≤dot b (along p d a) := by
  classical
  let S := (Icc (-A) A ×ˢ Icc (-B) B ×ˢ Icc (-C) C).filter fun a =>
    0≤a.1*a.2.1 ∧ 0≤dot a p ∧ dot a d<0
  have member (b : V) : b∈S ↔ box A B C b ∧ 0≤dot b p ∧ dot b d<0 := by
    simp only [S,mem_filter,mem_product,mem_Icc,box,Bounded,and_assoc]
  have e₁ : box A B C (1,0,0) := by unfold box Bounded; dsimp; omega
  have e₂ : box A B C (0,1,0) := by unfold box Bounded; dsimp; omega
  have e₃ : box A B C (0,0,1) := by unfold box Bounded; dsimp; omega
  have x : 0≤dot (1,0,0) p := by simpa [dot] using hp.1
  have y : 0≤dot (0,1,0) p := by simpa [dot] using hp.2.1
  have z : 0≤dot (0,0,1) p := by simpa [dot] using hp.2.2.1
  have nonempty : S.Nonempty := by
    by_cases h : d.1<0
    · exact ⟨_,(member _).mpr ⟨e₁,x,by simpa [dot] using h⟩⟩
    by_cases k : d.2.1<0
    · exact ⟨_,(member _).mpr ⟨e₂,y,by simpa [dot] using k⟩⟩
    have neg : d.2.2<0 := by
      by_contra bad
      unfold mass at zero
      exact ne (Prod.ext (by change d.1=0; omega)
        (Prod.ext (by change d.2.1=0; omega) (by change d.2.2=0; omega)))
    exact ⟨_,(member _).mpr ⟨e₃,z,by simpa [dot] using neg⟩⟩
  obtain ⟨a,mem,best⟩ := exists_min_image S (fun a => (dot a p:ℝ) / ((-dot a d:ℤ):ℝ)) nonempty
  obtain ⟨ba,pa,da⟩ := (member a).mp mem
  have keep (b : V) (bb : box A B C b) (pb : 0≤dot b p) : 0≤dot b (along p d a) := by
    rw [linear]
    rcases lt_or_ge (dot b d) 0 with neg|pos
    · have cross := (div_le_div_iff₀
        (by exact_mod_cast (neg_pos.mpr da) : (0:ℝ)<((-dot a d:ℤ):ℝ))
        (by exact_mod_cast (neg_pos.mpr neg) : (0:ℝ)<((-dot b d:ℤ):ℝ))).mp
          (best b ((member _).mpr ⟨bb,pb,neg⟩))
      have h : dot a p * (-dot b d) ≤ dot b p * (-dot a d) := by exact_mod_cast cross
      linarith only [h]
    · exact add_nonneg (mul_nonneg (neg_pos.mpr da).le pb) (mul_nonneg pa pos)
  refine ⟨a,ba,pa,da,⟨?_,?_,?_,?_⟩,keep⟩
  · simpa [dot] using keep _ e₁ x
  · simpa [dot] using keep _ e₂ y
  · simpa [dot] using keep _ e₃ z
  · rw [total,zero,mul_zero,add_zero]
    exact mul_pos (neg_pos.mpr da) hp.2.2.2

/-- Choose the endpoint where the strict comparison survives. -/
private theorem toward (ha : 1≤A) (hb : 1≤B) (hc : 1≤C)
    (hp : point p) (zero : mass d=0) (ne : d≠0) (strict : 0<dot f p)
    (child : ∀ e a : V, (e=d ∨ e= -d) → box A B C a → dot a e<0 →
      point (along p e a) → 0<dot f (along p e a) → reduceTo A B C (along p e a) f) :
    reduceTo A B C p f := by
  have take (e : V) (side : e=d ∨ e= -d) (flat : mass e=0) (dir : e≠0) (gain : 0≤dot f e) :
      reduceTo A B C p f := by
    obtain ⟨a,ba,pa,da,pp,ap⟩ := endpoint ha hb hc hp flat dir
    have better : 0<dot f (along p e a) := by
      rw [linear]
      exact add_pos_of_pos_of_nonneg (mul_pos (neg_pos.mpr da) strict) (mul_nonneg pa gain)
    obtain ⟨v,bv,keep,ok⟩ := child e a side ba da pp better
    exact ⟨v,bv,fun b bb h => keep b bb (ap b bb h),ok⟩
  rcases le_total 0 (dot f d) with pos|neg
  · exact take d (Or.inl rfl) zero ne pos
  have rev : mass (-d)=0 := by
    change -d.1 + -d.2.1 + -d.2.2 = 0
    unfold mass at zero
    omega
  exact take (-d) (Or.inr rfl) rev (neg_ne_zero.mpr ne) (by rw [opposite]; omega)

private def turn (a : V) : V := (a.2.1-a.2.2,a.2.2-a.1,a.1-a.2.1)
private def cross (a b : V) : V :=
  (a.2.1*b.2.2-a.2.2*b.2.1,a.2.2*b.1-a.1*b.2.2,a.1*b.2.1-a.2.1*b.1)

/-- The products in the determinant have the same sign, so their
difference is bounded by the larger magnitude. -/
private theorem bounded_cross {b : V} (ha : box A B C a) (hb : box A B C b) :
    (cross a b).2.2 ≤ A*B := by
  have prod {u v : ℤ} (hu : Bounded A u) (hv : Bounded B v) : Bounded (A*B) (u*v) := by
    rw [Bounded,← abs_le,abs_mul]
    exact mul_le_mul (abs_le.mpr hu) (abs_le.mpr hv) (abs_nonneg _)
      ((abs_nonneg _).trans (abs_le.mpr hu))
  have high := (prod ha.1 hb.2.1).2
  have low := (prod hb.1 ha.2.1).1
  have same : 0≤(a.1*b.2.1)*(b.1*a.2.1) := by
    rw [show (a.1*b.2.1)*(b.1*a.2.1)=a.1*a.2.1*(b.1*b.2.1) by ring]
    exact mul_nonneg ha.2.2.2 hb.2.2.2
  change a.1*b.2.1-a.2.1*b.1 ≤ A*B
  rw [mul_comm a.2.1]
  rcases mul_nonneg_iff.mp same with h|h <;> omega

private theorem on_line (p a b f : V) :
    dot f (along p (turn a) b) =
    mass p * dot f (cross a b) + dot a p * dot f (turn b) := by
  rw [linear]
  unfold dot turn cross mass
  ring

private theorem on_reverse (p a b f : V) :
    dot f (along p (-turn a) b) =
    mass p * dot f (cross b a) - dot a p * dot f (turn b) := by
  rw [linear,opposite,opposite]
  unfold dot turn cross mass
  ring

private theorem scaled {q : V} (massPos : 0<mass p) (bound : q.2.2≤A*B)
    {u : V} (eq : ∀ g, dot g u = mass p * dot g q) (h : 0<dot f u) : reduceTo A B C u f := by
  rw [eq] at h
  refine ⟨q,bound,?_,pos_of_mul_pos_right h massPos.le⟩
  intro g _ hg
  rw [eq] at hg
  exact nonneg_of_mul_nonneg_right hg massPos

/-- On a supporting line the two endpoints have representatives given
by cross products. A normal parallel to (1,1,1) cannot define this line. -/
private theorem face (hA : 1≤A) (hb : 1≤B) (hc : 1≤C) (hp : point p) (ba : box A B C a)
    (active : dot a p=0) (nonzero : a≠0) (strict : 0<dot f p) :
    reduceTo A B C p f := by
  have zero : mass (turn a)=0 := by unfold mass turn; dsimp; omega
  have ne : turn a≠0 := by
    intro h
    have y : a.1-a.2.1=0 := congrArg (fun z : V => z.2.2) h
    have z : a.2.2-a.1=0 := congrArg (fun z : V => z.2.1) h
    have e : a.1*mass p=0 := by
      rw [← active]
      unfold mass dot
      rw [show a.2.1=a.1 by omega,show a.2.2=a.1 by omega]
      ring
    have x := (mul_eq_zero.mp e).resolve_right hp.2.2.2.ne'
    exact nonzero (Prod.ext x (Prod.ext (by change a.2.1=0; omega)
      (by change a.2.2=0; omega)))
  apply toward hA hb hc hp zero ne strict
  intro e b he bb _ _ big
  rcases he with rfl|rfl
  · refine scaled hp.2.2.2 (bounded_cross ba bb) ?_ big
    intro f
    rw [on_line,active,zero_mul,add_zero]
  · refine scaled hp.2.2.2 (bounded_cross bb ba) ?_ big
    intro f
    rw [on_reverse,active,zero_mul,sub_zero]

private theorem vertex (ha : 1≤A) (hb : 1≤B) (hc : 1≤C)
    (hp : point p) (strict : 0<dot f p) : reduceTo A B C p f := by
  apply toward (d:=(1,-1,0)) ha hb hc hp (by decide) (by decide) strict
  intro d a _ ba neg u big
  have active : dot a (along p d a)=0 := by rw [linear]; ring
  have nonzero : a≠0 := by
    intro h
    rw [h] at neg
    have : dot 0 d=0 := by change 0*d.1+0*d.2.1+0*d.2.2=0; ring
    omega
  exact face ha hb hc u ba active nonzero big

/-- Coordinate comparisons can use either direction on one axis, or
both slopes in the same direction on the two axes. -/
def Preserves (U V C x y m X Y M : ℕ) : Prop :=
  ∀ a b c d e f : ℕ, a≤U → b≤V → c≤C → d≤U → e≤V → f≤C →
    ((a≤d ∧ b≤e) ∨ (d≤a ∧ e≤b)) →
    a*x+b*y+c*m ≤ d*x+e*y+f*m → a*X+b*Y+c*M ≤ d*X+e*Y+f*M

variable {U V' D x y m X Y M t i j k r s l : ℕ}

private def diff (i j k r s l : ℕ) : V := ((r:ℤ)-i,(s:ℤ)-j,(l:ℤ)-k)

private theorem value (x y m i j k r s l : ℕ) :
    dot (diff i j k r s l) (x,y,m) =
      ((r*x+s*y+l*m : ℕ):ℤ)-((i*x+j*y+k*m : ℕ):ℤ) := by
  unfold dot diff
  push_cast
  ring

private theorem convert_weak (h : weak U V' D (x,y,m) (X,Y,M)) :
    Preserves U V' D x y m X Y M := by
  intro a b c d e f ha hb hc hd he hf same old
  have sig : box U V' D (diff a b c d e f) := by
    refine ⟨?_,?_,?_,?_⟩
    · change Bounded _ ((d:ℤ)-a)
      unfold Bounded
      omega
    · change Bounded _ ((e:ℤ)-b)
      unfold Bounded
      omega
    · change Bounded _ ((f:ℤ)-c)
      unfold Bounded
      omega
    · change 0≤((d:ℤ)-a)*((e:ℤ)-b)
      rcases same with ab|de
      · exact mul_nonneg (by omega) (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have test := h _ sig
  rw [value,value] at test
  omega

/-- Preserve one strict comparison with arbitrary coefficients and
all the weak comparisons above. If both ratios are at most t, each
numerator is at most tUV and the denominator at most UV. -/
theorem shrink (hu : 1≤U) (hv : 1≤V') (ht : 0<t) (clip : t≤D)
    (hm : 0<m) (hx : x≤t*m) (hy : y≤t*m)
    (bad : i*x+j*y+k*m < r*x+s*y+l*m) :
    ∃ X Y M : ℕ, 0<M ∧ M≤U*V' ∧ X≤t*M ∧ Y≤t*M ∧
      Preserves U V' D x y m X Y M ∧ i*X+j*Y+k*M < r*X+s*Y+l*M := by
  have hp : point (x,y,m) := by unfold point mass; dsimp; omega
  have strict : 0<dot (diff i j k r s l) (x,y,m) := by rw [value]; omega
  have hU : 1≤(U:ℤ) := by omega
  have hV : 1≤(V':ℤ) := by omega
  have hD : 1≤(D:ℤ) := by omega
  obtain ⟨⟨a,b,c⟩,lim,test,strict'⟩ := vertex hU hV hD hp strict
  have ex := test (1,0,0) (by unfold box Bounded; dsimp; omega)
  have ey := test (0,1,0) (by unfold box Bounded; dsimp; omega)
  have em := test (0,0,1) (by unfold box Bounded; dsimp; omega)
  simp only [dot,one_mul,zero_mul,zero_add,add_zero] at ex ey em
  have pa : 0≤a := ex (by omega)
  have pb : 0≤b := ey (by omega)
  have pc : 0≤c := em (by omega)
  have eq : ((a.toNat:ℤ),(b.toNat:ℤ),(c.toNat:ℤ)) = (a,b,c) := by
    rw [Int.toNat_of_nonneg pa,Int.toNat_of_nonneg pb,Int.toNat_of_nonneg pc]
  rw [← eq] at test strict'
  have keep := convert_weak test
  rw [value] at strict'
  have bound : c.toNat≤U*V' := by
    change c≤(U:ℤ)*V' at lim
    rw [← Nat.cast_mul] at lim
    omega
  have p := keep 1 0 0 0 0 t hu (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    (Nat.zero_le _) clip (Or.inr ⟨by decide,le_rfl⟩)
  have q := keep 0 1 0 0 0 t (Nat.zero_le _) hv (Nat.zero_le _) (Nat.zero_le _)
    (Nat.zero_le _) clip (Or.inr ⟨le_rfl,by decide⟩)
  simp only [zero_mul,one_mul,zero_add,add_zero] at p q
  have u := p hx
  have v := q hy
  have final : i*a.toNat+j*b.toNat+k*c.toNat < r*a.toNat+s*b.toNat+l*c.toNat := by omega
  refine ⟨_,_,_,?_,bound,u,v,keep,final⟩
  by_contra zero
  have ec : c.toNat=0 := by omega
  rw [ec,mul_zero] at u v
  rw [ec,show a.toNat=0 by omega,show b.toNat=0 by omega] at final
  simp at final

#print axioms shrink
end PalletLoading.Support.Vertex
