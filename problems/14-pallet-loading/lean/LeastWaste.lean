import LeastCone

/-! Area bounds with independently changed axes. The orientation counts
must be shared, since both changes start from one genuine packing. -/
namespace PalletLoading.Least
open AxisChange

variable {I J : Instance} {n s t : ℕ} {u v c p l r : Dir}

/-- Signed waste makes the test meaningful on negative instances. -/
def waste (I : Instance) (n : ℕ) : ℤ :=
  (I.W:ℤ)*I.H - (n:ℤ)*(I.sides.x:ℤ)*I.sides.y

def loss (I : Instance) (n : ℕ) (u : Dir) := waste (tight I u) n

def mixed (I : Instance) (n : ℕ) (u v : Dir) : ℤ :=
  let A := tight I u
  let B := tight I v
  (A.W:ℤ)*B.H + (B.W:ℤ)*A.H - (n:ℤ)*((u.x:ℤ)*v.y + (u.y:ℤ)*v.x)

theorem mixed_area (ok : I.Ok) (pack : I.Packs n) (u v : Dir) :
    n*(u.x*v.y+u.y*v.x) ≤
      (tight I u).W * (tight I v).H + (tight I v).W * (tight I u).H := by
  obtain ⟨o,-,p⟩ := Support.compatible ok.1 ok.2 pack
  have areas (x y : Dir) :
      Support.count o false * (x.y*y.x) + Support.count o true * (x.x*y.y) ≤
      (tight I x).W * (tight I y).H := by
    have e := p.walls (u:=x.x) (v:=x.y) (r:=y.x) (s:=y.y) (m:=1)
      ok.1 ok.2 (by decide) (Or.inl (one_dvd _)) (Or.inl (one_dvd _))
    exact (Nat.le_add_right _ _).trans e
  have bound := Nat.add_le_add (areas u v) (areas v u)
  apply le_trans _ bound
  conv_lhs => rw [← Support.split o]
  exact le_of_eq (by ring)

theorem mixed_nonneg (ok : I.Ok) (pack : I.Packs n) (u v : Dir) :
    0 ≤ mixed I n u v := by
  unfold mixed
  apply sub_nonneg.mpr
  exact_mod_cast mixed_area ok pack u v

theorem diagonal (I : Instance) (n : ℕ) (c : Dir) : mixed I n c c = 2*loss I n c := by
  simp only [mixed,loss,waste,tight]
  ring

theorem loss_nonneg (ok : I.Ok) (pack : I.Packs n) (u : Dir) :
    0 ≤ loss I n u := by
  have h := mixed_nonneg ok pack u u
  rw [diagonal] at h
  omega

def Pass (I : Instance) (n : ℕ) (l r : Dir) : Prop :=
  0 ≤ loss I n (mid l r) ∧ 0 ≤ loss I n l ∧ 0 ≤ loss I n r ∧
  0 ≤ mixed I n (mid l r) l ∧ 0 ≤ mixed I n (mid l r) r

instance (I : Instance) (n : ℕ) (l r : Dir) : Decidable (Pass I n l r) := by
  unfold Pass
  infer_instance

theorem necessary (ok : I.Ok) (pack : I.Packs n) (l r : Dir) : Pass I n l r :=
  ⟨loss_nonneg ok pack _,loss_nonneg ok pack _,loss_nonneg ok pack _,
    mixed_nonneg ok pack _ _,mixed_nonneg ok pack _ _⟩

theorem ray_identity (ok : I.Ok) (ad : Permitted I c) (near : Adjacent c p)
    (n s t : ℕ) :
    loss I n (blend c p s t) =
      (s:ℤ)^2 * loss I n c + (s:ℤ)*t*mixed I n c p + (t:ℤ)^2 * loss I n p := by
  obtain ⟨pos,A,B,e⟩ := ad
  have width := linear_wall ok pos e.1 near s t
  have height := linear_wall ok pos e.2 near s t
  simp only [loss,waste,mixed,tight] at *
  rw [width,height]
  simp only [blend]
  push_cast
  ring

theorem ray_minimum (ok : I.Ok) (ad : Permitted I c) (near : Adjacent c p)
    (cost : 0 ≤ loss I n c) (cross : 0 ≤ mixed I n c p)
    (side : 0 ≤ loss I n p) (hs : 0 < s) (t : ℕ) :
    loss I n c ≤ loss I n (blend c p s t) := by
  rw [ray_identity ok ad near]
  have big : (1:ℤ) ≤ s := by omega
  have upper : (1:ℤ) ≤ (s:ℤ)^2 := by
    rw [pow_two]
    simpa using mul_le_mul big big (by decide) (by omega)
  have a := mul_le_mul_of_nonneg_right upper cost
  rw [one_mul] at a
  have b : 0 ≤ (s:ℤ)*t*mixed I n c p := mul_nonneg (mul_nonneg (by omega) (by omega)) cross
  have e : 0 ≤ (t:ℤ)^2 * loss I n p := mul_nonneg (sq_nonneg _) side
  omega

theorem Frame.minimum (f : Frame I l r) (ok : I.Ok) (pass : Pass I n l r)
    (ad : Permitted I u) : loss I n (mid l r) ≤ loss I n u := by
  obtain ⟨p,s,t,which,hs,rfl⟩ := f.decompose ad
  obtain ⟨cost,left,right,m₁,m₂⟩ := pass
  rcases which with rfl|rfl
  · exact ray_minimum ok f.center (Or.inl f.neighbors.mediant_left) cost m₁ left hs t
  · exact ray_minimum ok f.center (Or.inr f.neighbors.mediant_right) cost m₂ right hs t

theorem wall_monotone (ok : I.Ok) (same : Identical I J) (n : ℕ) :
    loss I n J.sides ≤ waste J n := by
  have x : wall I.sides J.sides I.W ≤ J.W := (Support.wall_iff ok.1 ok.2).mp same.1.fit
  have y : wall I.sides J.sides I.H ≤ J.H := (Support.wall_iff ok.1 ok.2).mp same.2.fit
  simp only [loss,waste,tight]
  apply sub_le_sub_right
  exact_mod_cast Nat.mul_le_mul x y

theorem Frame.all_representatives (f : Frame I l r) (ok : I.Ok) (pass : Pass I n l r)
    (same : Identical I J) (other : J.Ok) :
    loss I n (mid l r) ≤ waste J n ∧ loss I n (mid l r) ≤ waste (primitive J) n := by
  obtain ⟨pos,e,-⟩ := primitive_spec other
  exact ⟨(f.minimum ok pass (same.permitted other)).trans (wall_monotone ok same n),
    (f.minimum ok pass ((same.trans e).permitted pos)).trans (wall_monotone ok (same.trans e) n)⟩

def least (I : Instance) := tight I (canonical I)

def test (I : Instance) (n : ℕ) := decide (Pass I n (parents I).1 (parents I).2)

/-- A failed test proves nonexistence. If all five tests pass, the
chosen board minimizes waste unconditionally among all exact profile
representatives, also after the competing sides are divided by their gcd. -/
theorem arithmetic (ok : I.Ok) (n : ℕ) :
    (test I n = false → ¬I.Packs n) ∧
    (test I n = true → 0 ≤ waste (least I) n ∧
      ∀ J, J.Ok → Identical I J →
        waste (least I) n ≤ waste J n ∧ waste (least I) n ≤ waste (primitive J) n) := by
  have f := parent_spec ok
  constructor
  · intro no pack
    have yes : test I n = true := decide_eq_true (necessary ok pack _ _)
    exact Bool.false_ne_true (no.symm.trans yes)
  · intro yes
    have pass : Pass I n (parents I).1 (parents I).2 := of_decide_eq_true yes
    exact ⟨pass.1,fun _ other e => f.all_representatives ok pass e other⟩

/-- The same least representative works for every feasible count.
The equivalence and all the area tests use real positions and independent
quarter turns through the original packing predicate. -/
theorem minimal (ok : I.Ok) :
    (least I).Ok ∧ (least I).sides.x.Coprime (least I).sides.y ∧
    Identical I (least I) ∧
    (∀ n, I.Packs n ↔ (least I).Packs n) ∧
    ∀ n, I.Packs n → 0 ≤ waste (least I) n ∧
      ∀ J, J.Ok → Identical I J →
        waste (least I) n ≤ waste J n ∧ waste (least I) n ≤ waste (primitive J) n := by
  have f := parent_spec ok
  have e := compact ok f.center
  exact ⟨f.center.1,f.neighbors.mediant_left.primitive,e,
    fun n => e.equivalent ok f.center.1 n,
    fun n h => (arithmetic ok n).2 (decide_eq_true (necessary ok h _ _))⟩

theorem ray_constant (ok : I.Ok) (ad : Permitted I c) (near : Adjacent c p) (hs : 0 < s)
    (cross : 0 ≤ mixed I n c p) (side : 0 ≤ loss I n p) :
    (∀ t, loss I n (blend c p s t) = (s:ℤ)^2*loss I n c) ↔
       mixed I n c p = 0 ∧ loss I n p = 0 := by
  constructor
  · intro h
    have atOne := h 1
    rw [ray_identity ok ad near] at atOne
    simp only [Int.natCast_one,mul_one,one_pow,one_mul] at atOne
    have lt : 0 ≤ (s:ℤ)*mixed I n c p := mul_nonneg (by omega) cross
    have zero : (s:ℤ)*mixed I n c p = 0 := by omega
    exact ⟨(mul_eq_zero.mp zero).resolve_left (by omega),by omega⟩
  · rintro ⟨ha,hb⟩ t
    rw [ray_identity ok ad near,ha,hb,mul_zero,mul_zero,add_zero,add_zero]

end PalletLoading.Least
