import SupportRays

/-! A quadratic bound for a representative of every sign pattern in
three homogeneous coordinates. Intersect the nonnegative cone with the
plane of fixed coordinate sum. From any point, take the two endpoints
of a line through it. In each supporting line repeat once. Each final
point is proportional to a cross product of two bounded normals.
Summing the four integer representatives preserves strict signs too. -/

namespace PalletLoading.Support.Rays.Cone
open Finset

private abbrev V := ℤ × ℤ × ℤ

private def dot (a p : V) := a.1*p.1 + a.2.1*p.2.1 + a.2.2*p.2.2
private def mass (p : V) := p.1+p.2.1+p.2.2
private def box (B : ℤ) (a : V) :=
  Bounded B a.1 ∧ Bounded B a.2.1 ∧ Bounded B a.2.2
private def point (p : V) := 0≤p.1 ∧ 0≤p.2.1 ∧ 0≤p.2.2 ∧ 0<mass p
private def along (p d a : V) : V :=
  (-dot a d*p.1 + dot a p*d.1, -dot a d*p.2.1 + dot a p*d.2.1,
    -dot a d*p.2.2 + dot a p*d.2.2)
private def reduceTo (B R : ℤ) (p : V) : Prop :=
  ∃ v, box R v ∧ ∀ a, box B a → Keeps (dot a p) (dot a v)

variable {B R : ℤ} {p d a : V}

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
private theorem endpoint (hb : 1≤B) (hp : point p) (zero : mass d=0) (ne : d≠0) :
    ∃ a, box B a ∧ 0≤dot a p ∧ dot a d<0 ∧ point (along p d a) ∧
      ∀ b, box B b → 0≤dot b p → 0≤dot b (along p d a) := by
  classical
  let axis := Icc (-B) B
  let S := (axis ×ˢ axis ×ˢ axis).filter fun a => 0≤dot a p ∧ dot a d<0
  have member (b : V) : b∈S ↔ box B b ∧ 0≤dot b p ∧ dot b d<0 := by
    simp only [S,axis,mem_filter,mem_product,mem_Icc,box,Bounded]
  have e₁ : box B (1,0,0) := by unfold box Bounded; dsimp; omega
  have e₂ : box B (0,1,0) := by unfold box Bounded; dsimp; omega
  have e₃ : box B (0,0,1) := by unfold box Bounded; dsimp; omega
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
  have keep (b : V) (bb : box B b) (pb : 0≤dot b p) : 0≤dot b (along p d a) := by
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

private theorem dot_add (a u v : V) : dot a (u+v) = dot a u + dot a v := by
  change a.1*(u.1+v.1)+a.2.1*(u.2.1+v.2.1)+a.2.2*(u.2.2+v.2.2) = _
  unfold dot
  ring

private theorem combine (u v : V) (hu : box R u) (hv : box R v) : box (R+R) (u+v) := by
  change box (R+R) (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)
  unfold box Bounded at hu hv ⊢
  dsimp
  omega

/-- A strict inequality at p survives at one of the two endpoints.
Both endpoints preserve every weak inequality at p. -/
private theorem bisect (hb : 1≤B) (hp : point p) (zero : mass d=0) (ne : d≠0)
    (child : ∀ e a : V, (e=d ∨ e= -d) → box B a → dot a e<0 →
      point (along p e a) → reduceTo B R (along p e a)) :
    reduceTo B (R+R) p := by
  have rev : mass (-d)=0 := by
    change -d.1 + -d.2.1 + -d.2.2 = 0
    unfold mass at zero
    omega
  obtain ⟨a,ba,pa,da,pp,ap⟩ := endpoint hb hp zero ne
  obtain ⟨b,bb,pb,db,pn,bp⟩ := endpoint hb hp rev (neg_ne_zero.mpr ne)
  obtain ⟨u,bu,gu⟩ := child d a (Or.inl rfl) ba da pp
  obtain ⟨v,bv,gv⟩ := child (-d) b (Or.inr rfl) bb db pn
  refine ⟨u+v,combine u v bu bv,?_⟩
  intro f bf
  rw [dot_add]
  have ux := gu f bf
  have vx := gv f bf
  constructor
  · intro h
    exact add_nonneg (ux.1 (ap f bf h)) (vx.1 (bp f bf h))
  intro h
  rcases le_total 0 (dot f d) with pos|neg
  · apply add_pos_of_pos_of_nonneg _ (vx.1 (bp f bf h.le))
    apply ux.2
    rw [linear]
    exact add_pos_of_pos_of_nonneg (mul_pos (neg_pos.mpr da) h) (mul_nonneg pa pos)
  · apply add_pos_of_nonneg_of_pos (ux.1 (ap f bf h.le))
    apply vx.2
    rw [linear,opposite f]
    exact add_pos_of_pos_of_nonneg (mul_pos (neg_pos.mpr db) h)
      (mul_nonneg pb (neg_nonneg.mpr neg))

private def turn (a : V) : V := (a.2.1-a.2.2,a.2.2-a.1,a.1-a.2.1)
private def cross (a b : V) : V :=
  (a.2.1*b.2.2-a.2.2*b.2.1,a.2.2*b.1-a.1*b.2.2,a.1*b.2.1-a.2.1*b.1)

private theorem component {x y z t : ℤ} (hx : Bounded B x) (hy : Bounded B y)
    (hz : Bounded B z) (ht : Bounded B t) : Bounded (2*(B*B)) (x*y-z*t) := by
  have prod {u v : ℤ} (hu : Bounded B u) (hv : Bounded B v) : Bounded (B*B) (u*v) := by
    rw [Bounded,← abs_le,abs_mul]
    exact mul_le_mul (abs_le.mpr hu) (abs_le.mpr hv) (abs_nonneg _)
      ((abs_nonneg _).trans (abs_le.mpr hu))
  have h := prod hx hy
  have k := prod hz ht
  unfold Bounded at h k ⊢
  omega

private theorem bounded_cross {b : V} (ha : box B a) (hb : box B b) :
    box (2*(B*B)) (cross a b) :=
  ⟨component ha.2.1 hb.2.2 ha.2.2 hb.2.1,
   component ha.2.2 hb.1 ha.1 hb.2.2,
   component ha.1 hb.2.1 ha.2.1 hb.1⟩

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

private theorem scaled {q : V} (massPos : 0<mass p) (bound : box R q)
    {u : V} (eq : ∀ f, dot f u = mass p * dot f q) : reduceTo B R u := by
  refine ⟨q,bound,?_⟩
  intro f _
  rw [eq]
  exact ⟨fun h => nonneg_of_mul_nonneg_right h massPos,
    fun h => pos_of_mul_pos_right h massPos.le⟩

/-- On a supporting line the two endpoints have representatives given
by cross products. A normal parallel to (1,1,1) cannot define this line. -/
private theorem face (hb : 1≤B) (hp : point p) (ba : box B a)
    (active : dot a p=0) (nonzero : a≠0) :
    reduceTo B (2*(B*B)+2*(B*B)) p := by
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
  apply bisect hb hp zero ne
  intro e b he bb _ _
  rcases he with rfl|rfl
  · apply scaled hp.2.2.2 (bounded_cross ba bb)
    intro f
    rw [on_line,active,zero_mul,add_zero]
  · apply scaled hp.2.2.2 (bounded_cross bb ba)
    intro f
    rw [on_reverse,active,zero_mul,sub_zero]

private theorem four (hb : 1≤B) (hp : point p) : reduceTo B (8*(B*B)) p := by
  have split : 8*(B*B)=2*(B*B)+2*(B*B)+(2*(B*B)+2*(B*B)) := by ring
  rw [split]
  apply bisect (d:=(1,-1,0)) hb hp (by decide) (by decide)
  intro d a _ ba neg u
  have active : dot a (along p d a)=0 := by rw [linear]; ring
  have nonzero : a≠0 := by
    intro h
    rw [h] at neg
    have : dot 0 d=0 := by change 0*d.1+0*d.2.1+0*d.2.2=0; ring
    omega
  exact face hb u ba active nonzero

/-- A nonnegative homogeneous triple with positive last coordinate
has a representative whose coordinates are each at most 8 B². Every
weak and strict comparison with coefficients in [-B,B] is preserved. -/
theorem quadratic {x y m : ℤ} (hb : 1≤B) (hx : 0≤x) (hy : 0≤y) (hm : 0<m) :
    ∃ X Y M : ℤ, 0≤X ∧ X≤8*(B*B) ∧ 0≤Y ∧ Y≤8*(B*B) ∧ 0<M ∧ M≤8*(B*B) ∧
      Same B x y m X Y M := by
  have p : point (x,y,m) := ⟨hx,hy,hm.le,by unfold mass; dsimp; omega⟩
  obtain ⟨u,b,s⟩ := four hb p
  have ex := s (1,0,0) (by unfold box Bounded; dsimp; omega)
  have ey := s (0,1,0) (by unfold box Bounded; dsimp; omega)
  have em := s (0,0,1) (by unfold box Bounded; dsimp; omega)
  simp only [dot,one_mul,zero_mul,zero_add,add_zero] at ex ey em
  refine ⟨u.1,u.2.1,u.2.2,ex.1 hx,b.1.2,ey.1 hy,b.2.1.2,em.2 hm,b.2.2.2,?_⟩
  intro a c d ha hc hd
  exact s (a,c,d) ⟨ha,hc,hd⟩

#print axioms quadratic


end PalletLoading.Support.Rays.Cone
