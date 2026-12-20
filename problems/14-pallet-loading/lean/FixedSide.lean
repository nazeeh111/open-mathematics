import GridLift
import GridBoundary
import Mathlib.Order.WellQuasiOrder

/-! A single bound on the number of grids for every fixed short side.
The subsequence argument gives no computable bound as a function of a. -/
namespace PalletLoading.Grids
open Finset Lines

variable {a b W H n k : ℕ}

/-- This record is used only in the finiteness proof. -/
structure Sample (a : ℕ) where
  b : ℕ
  W : ℕ
  H : ℕ
  n : ℕ
  E : ℕ
  sign : Bool
  bp : 0<b
  fw : Fill a b W
  fh : Fill a b H
  small : E≤8*a^2
  count : W*H=n*(a*b)+wasteValue sign W H b E
  witness : ∃ (Z : Fin n → Box) (f g : ℕ → ℕ),
    Good Z W H a b ∧ Table (missing Z W H) b (W%b) (H%b) sign f g ∧
    E=(∑ i ∈ range b, f i) + ∑ j ∈ range b, g j

private theorem sample_of_bad (ha : 0<a) (hb : 0<b)
    (bw : b≤W) (bh : b≤H) (fw : Fill a b W) (fh : Fill a b H)
    (p : RealPacks W H a b n) (bad : ¬Cert W H a b (k+8) (n*(a*b))) :
    ∃ z : Sample a, ¬Cert z.W z.H a z.b (k+8) (z.n*(a*z.b)) := by
  obtain ⟨Z,h⟩ := integer_boxes p
  obtain ⟨s,f,g,d⟩ := decompose h hb
  let E := (∑ i ∈ range b, f i) + ∑ j ∈ range b, g j
  have hc : (cover Z).card = n*(a*b) := by
    unfold cover
    rw [card_biUnion (by intro i _ j _ e; exact h.sep i j e)]
    have tile (i : Fin n) : (Z i).cells.card=a*b := by
      rw [Box.size]
      rcases h.dir i with ⟨e,r⟩|⟨e,r⟩ <;> simp [e,r,Nat.mul_comm]
    rw [sum_congr rfl (fun i _ => tile i)]
    simp
  have he : W*H=n*(a*b)+wasteValue s W H b E := by
    have e := sum_sdiff h.sub (f:=fun _ => (1:ℕ))
    simp only [sum_const,smul_eq_mul,mul_one,hc,Box.size,board] at e
    have hw : (missing Z W H).card = wasteValue s W H b E := actual d hb
    rw [← hw]
    change (missing Z W H).card+n*(a*b)=W*H at e
    omega
  have bound : E ≤ 8*a^2 := by
    by_contra! too
    have waste : bar W H b + 8*a^2*b ≤ wasteValue s W H b E := by
      unfold wasteValue
      apply Nat.add_le_add
      · unfold bar
        cases s
        · exact min_le_right _ _
        · exact min_le_left _ _
      · rw [mul_comm b]
        exact Nat.mul_le_mul_right b too.le
    exact bad ((approximate ha hb bw bh fw fh).weaken (by omega) (by omega))
  exact ⟨⟨b,W,H,n,E,s,hb,fw,fh,bound,he,⟨Z,f,g,h,d,rfl⟩⟩,bad⟩

private def code (a x : ℕ) := (x, x%a, a-x%a, 8*a^2+1-x)
private def axisCode (a b W : ℕ) :=
  (code a (W/b),code a (W%b),code a (b-W%b))
private def sideCode (s : Bool) : ℕ × ℕ := if s then (1,0) else (0,1)
private def key (z : Sample a) :=
  (sideCode z.sign, z.E, 8*a^2-z.E, axisCode a z.b z.W, axisCode a z.b z.H)

private theorem code_growth {x y E : ℕ} (ha : 0<a) (small : E≤8*a^2)
    (h : code a x ≤ code a y) : Growth a E x y := by
  obtain ⟨le,r,q,z⟩ := h
  have i := Nat.mod_lt x ha
  have j := Nat.mod_lt y ha
  change x ≤ y at le
  change x%a ≤ y%a at r
  change a-x%a ≤ a-y%a at q
  change 8*a^2+1-x ≤ 8*a^2+1-y at z
  unfold Growth
  omega

private theorem axis_growth {U d E : ℕ} (ha : 0<a) (small : E≤8*a^2)
    (h : axisCode a b W ≤ axisCode a d U) : AxisLift a E b d W U := by
  have q := code_growth ha small h.1
  exact ⟨q.1,q.2.1,code_growth ha small h.2.1,code_growth ha small h.2.2⟩

private theorem transfer {z y : Sample a} (ha : 0<a) (h : key z ≤ key y) :
    Cert y.W y.H a y.b (z.n+4) (y.n*(a*y.b)) := by
  have s : z.sign = y.sign := by
    have uniq : ∀ i j, sideCode i ≤ sideCode j → i=j := by
      intro i j
      cases i <;> cases j <;> decide
    exact uniq z.sign y.sign h.1
  have es : z.E=y.E := by
    have le : z.E≤y.E := h.2.1
    have rev : 8*a^2-y.E ≥ 8*a^2-z.E := h.2.2.1
    have u := y.small
    have v := z.small
    omega
  obtain ⟨Z,f,g,gZ,d,e⟩ := z.witness
  have p := lift ha z.bp y.bp gZ z.fw z.fh d e
    (axis_growth ha z.small h.2.2.2.1) (axis_growth ha z.small h.2.2.2.2)
  rw [s,es] at p
  exact p.weaken le_rfl (by have := y.count; omega)

local instance : WellQuasiOrderedLE ℕ :=
  wellQuasiOrderedLE_iff_wellFoundedLT.mpr inferInstance

theorem compact_bound (ha : 0<a) :
    ∃ M : ℕ, ∀ (b W H n : ℕ), 0<b → b≤W → b≤H → Fill a b W → Fill a b H →
      RealPacks W H a b n → Cert W H a b M (n*(a*b)) := by
  by_contra! no
  have seq (k : ℕ) : ∃ z : Sample a, ¬Cert z.W z.H a z.b (k+8) (z.n*(a*z.b)) := by
    obtain ⟨b,W,H,n,bp,bw,bh,fw,fh,p,bad⟩ := no (k+8)
    exact sample_of_bad ha bp bw bh fw fh p bad
  choose z bad using seq
  obtain ⟨g,hg⟩ := wellQuasiOrdered_le.exists_monotone_subseq (fun k => key (z k))
  let t := (z (g 0)).n
  have h : t ≤ g t := g.strictMono.id_le t
  have p := transfer (z:=z (g 0)) (y:=z (g t)) ha (hg 0 t (Nat.zero_le _))
  apply bad (g t)
  exact p.weaken (show t+4 ≤ g t+8 by omega) le_rfl

/-- Fix one tile side and allow the other side, both walls and n to vary.
The grids have integral corners, even for real-coordinate packings. -/
theorem fixed_side (ha : 0<a) :
    ∃ M : ℕ, ∀ (b W H n : ℕ), 0<b →
      (RealPacks W H a b n ↔ Cert W H a b M (n*(a*b))) := by
  obtain ⟨m,h⟩ := compact_bound ha
  refine ⟨m+1,?_⟩
  intro b W H n hb
  refine ⟨?_,fun p => p.sound ha hb⟩
  intro p
  by_cases bw : b≤W
  · by_cases bh : b≤H
    · obtain ⟨U,bu,wu,fw,wx⟩ := compact a b W bw
      obtain ⟨V,bv,hv,fh,hy⟩ := compact a b H bh
      have pp := AxisChange.transfer ha hb wx hy p
      have q := h b U V n hb bu bv fw fh pp
      exact (q.enlarge wu hv).weaken (by omega) le_rfl
    · exact (one_orientation ha hb p (Or.inr (by omega))).weaken (by omega) le_rfl
  · exact (one_orientation ha hb p (Or.inl (by omega))).weaken (by omega) le_rfl

private theorem swap_sides : RealPacks W H a b n ↔ RealPacks W H b a n := by
  rw [real_iff_nat,real_iff_nat]
  constructor
  · rintro ⟨w,h,x,y,d,f,s⟩
    exact ⟨w,h,x,y,fun i => (d i).symm,f,s⟩
  · rintro ⟨w,h,x,y,d,f,s⟩
    exact ⟨w,h,x,y,fun i => (d i).symm,f,s⟩

/-- The single bound M works for every choice of original inputs whose
shorter normalized tile side has the specified value. -/
theorem original_fixed (ha : 0<a) :
    ∃ M : ℕ, ∀ (A B u v n : ℕ), 0<u → 0<v →
      (let g := u.gcd v
       let b := max (u/g) (v/g)
       min (u/g) (v/g)=a →
       (RealPacks A B u v n ↔ Cert (A/g) (B/g) a b M (n*(a*b)))) := by
  obtain ⟨m,h⟩ := fixed_side ha
  refine ⟨m,?_⟩
  intro A B u v n hu _hv
  dsimp only
  intro e
  rw [normalize_gcd hu]
  rcases le_total (u/u.gcd v) (v/u.gcd v) with l|l
  · rw [min_eq_left l] at e
    rw [max_eq_right l,e]
    exact h _ _ _ _ (by omega)
  · rw [min_eq_right l] at e
    rw [max_eq_left l,e,swap_sides]
    exact h _ _ _ _ (by omega)

#print axioms compact_bound
#print axioms fixed_side
#print axioms original_fixed
end PalletLoading.Grids
