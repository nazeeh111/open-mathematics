import SupportSigns

/-! A polynomial bound on all five entries of each of the two probes.
The coefficients in the relevant linear comparisons depend on the
board dimensions and the requested count, independently of the size
of a proposed probe. The bound is deliberately generous. -/

namespace PalletLoading.Support
open AxisChange Lines

variable {W H a b n k l m z w u v D N : ℕ}

/-- Uniform bound on any entry of a short witness. This is a polynomial
in the numerical input values, so its bit length is linear in the sum
of the input bit lengths up to a constant factor. -/
def radius (W H n : ℕ) : ℕ :=
  let D := W*W+W+(H*H+H)+n+1
  let B := 2*(D*D)+D
  let C := 2*(B*B)
  let S := C*(C+1)+1
  2*(B*S)*(B+1)+1

def Probe.Short (p : Probe) (N : ℕ) : Prop :=
  p.u≤N ∧ p.v≤N ∧ p.r≤N ∧ p.s≤N ∧ p.m≤N

private theorem bound (W H n : ℕ) : 1≤radius W H n := by
  unfold radius
  exact Nat.le_add_left _ _

private theorem limited (ha : 0<a) (hb : 0<b)
    (hk : k≤D) (hl : l≤D) (u : W*W+W+1≤D) (v : H*H+H+1≤D)
    (size : (N:ℤ)=Rays.limit (2*(D*D)+D : ℕ))
    (first : k≤W/b*(H/a)) (second : l≤W/a*(H/b))
    (p : ∀ m z w, 0<m → m≤N → z≤N → w≤N → Pass W H a b k l m z w) :
    UnitTests W H a b k l := by
  intro m z w hm
  apply clip ha hb hm first second
  by_contra bad
  let x := min z (W*m)
  let y := min w (H*m)
  let B := 2*(D*D)+D
  change (N:ℤ)=Rays.limit B at size
  have pos : 1≤(B:ℤ) := by unfold B; omega
  obtain ⟨Z,V,M,zp,zu,vp,vu,mp,mu,s⟩ := Rays.two (x:=(x:ℤ)) (y:=(y:ℤ)) (m:=(m:ℤ))
    pos (by omega) (by omega) (by omega)
  have sig : Rays.Same B x y m Z.toNat V.toNat M.toNat := by
    rw [show (Z.toNat:ℤ)=Z by omega,show (V.toNat:ℤ)=V by omega,
      show (M.toNat:ℤ)=M by omega]
    exact s
  have mp' : 0<M.toNat := by omega
  exact fail_transfer ha hb hm mp' sig (min_le_right _ _) (min_le_right _ _)
    u v hk hl bad (p _ _ _ mp' (by omega) (by omega) (by omega))

private theorem swap_wall (ha : 0<a) (hb : 0<b) :
    wall W a b u v = wall W b a v u :=
  le_antisymm ((wall_le_iff ha hb).mpr (exchange ((wall_le_iff hb ha).mp le_rfl)))
    ((wall_le_iff hb ha).mpr (exchange ((wall_le_iff ha hb).mp le_rfl)))

private theorem pure (ha : 0<a) (hb : 0<b) (W : ℕ) :
    wall W a b 0 1 ≤ W/b := by
  apply (wall_le_iff ha hb).mpr
  intro i j h
  rw [mul_zero,mul_one,zero_add]
  exact (Nat.le_div_iff_mul_le hb).mpr (by omega)

private theorem caps (ha : 0<a) (hb : 0<b) (pos : 1≤N)
    (tests : ∀ p : Probe, p.Valid → p.Short N → p.Admits W H a b k l) :
    k≤W/b*(H/a) ∧ l≤W/a*(H/b) := by
  have first := tests ⟨0,1,1,0,1⟩ (by decide) (by simp [Probe.Short,pos])
  have second := tests ⟨1,0,0,1,1⟩ (by decide) (by simp [Probe.Short,pos])
  simp only [Probe.Admits,mul_zero,mul_one,zero_add,add_zero] at first second
  have one (T : ℕ) : wall T a b 1 0 ≤ T/a := by
    rw [swap_wall ha hb]
    exact pure hb ha _
  exact ⟨((Nat.le_add_right _ _).trans first).trans (Nat.mul_le_mul (pure ha hb W) (one H)),
    ((Nat.le_add_right _ _).trans second).trans (Nat.mul_le_mul (one W) (pure ha hb H))⟩

/-- It suffices to range over probes of polynomially bounded magnitude,
even though the original definition quantifies over arbitrary integers. -/
theorem short_iff (ha : 0<a) (hb : 0<b) (total : k+l=n) :
    Compatible W H a b k l ↔ ∀ p : Probe, p.Valid → p.Short (radius W H n) →
      p.Admits W H a b k l := by
  constructor
  · exact fun h p hp _ => (compatible_iff ha hb).mp h p hp
  intro tests
  obtain ⟨first,second⟩ := caps ha hb (bound W H n) tests
  let D := W*W+W+(H*H+H)+n+1
  have size : (radius W H n:ℤ)=Rays.limit (2*(D*D)+D : ℕ) := by
    unfold radius Rays.limit D
    push_cast
    rfl
  apply (units_iff ha hb).mpr
  constructor
  · apply limited ha hb (D:=D) (by omega) (by omega) (by omega) (by omega) size first second
    intro m z w hm hm' hz hw
    exact tests ⟨m,z,m,w,m⟩ ⟨hm,Or.inr dvd_rfl,Or.inl dvd_rfl⟩ ⟨hm',hz,hm',hw,hm'⟩
  · apply limited hb ha (D:=D) (by omega) (by omega) (by omega) (by omega) size second first
    intro m z w hm hm' hz hw
    have g := tests ⟨z,m,w,m,m⟩ ⟨hm,Or.inl dvd_rfl,Or.inr dvd_rfl⟩ ⟨hz,hm',hw,hm',hm'⟩
    change k*(m*w)+l*(z*m)+bar (wall W a b z m) (wall H a b w m) m ≤
      wall W a b z m * wall H a b w m at g
    rw [swap_wall ha hb,swap_wall (W:=H) ha hb,add_comm (k*(m*w))] at g
    exact g

/-- Every rejection by the family has a pair of probes of bounded size.
Every such pair accepted by the reader excludes a real packing by
verify_sound. The converse for arbitrary impossible packings is not claimed. -/
theorem bounded_iff (ha : 0<a) (hb : 0<b) :
    (∃ p q : Probe, p.Short (radius W H n) ∧ q.Short (radius W H n) ∧
      verify W H a b n p q=true) ↔ ¬∃ k l, k+l=n ∧ Compatible W H a b k l := by
  constructor
  · rintro ⟨p,q,_,_,good⟩
    exact (verify_iff ha hb).mp ⟨p,q,good⟩
  intro none
  by_contra absent
  let I (p : Probe) := p.span W H a b n
  let ok (p : Probe) := p.Valid ∧ p.Short (radius W H n)
  have base : ∃ p, ok p :=
    ⟨⟨1,1,1,1,1⟩,by decide,by simp [Probe.Short,bound W H n]⟩
  have ub (p : Probe) (_ : ok p) : (I p).2≤n := by
    dsimp only [I,Probe.span]
    unfold interval
    split_ifs <;> omega
  have pairs (p q : Probe) (hp : ok p) (hq : ok q) : (I p).1 ≤ (I q).2 := by
    apply le_of_not_gt
    intro bad
    apply absent
    refine ⟨p,q,hp.2,hq.2,?_⟩
    simp only [verify,decide_eq_true_eq]
    refine ⟨ha,hb,hp.1,hq.1,?_⟩
    change min (I p).2 (I q).2 < max (I p).1 (I q).1
    omega
  obtain ⟨k,hk,h⟩ := pairwise ok I base ub pairs
  have sum : k+(n-k)=n := by omega
  exact none ⟨k,n-k,sum,(short_iff ha hb sum).mpr
    (fun p hp sp => (p.span_iff.mp (h p ⟨hp,sp⟩)).2)⟩

#print axioms short_iff
#print axioms bounded_iff
end PalletLoading.Support
