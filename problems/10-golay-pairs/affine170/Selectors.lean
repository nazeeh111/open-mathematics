import Affine85
import FixedFoldObstruction

/-! From the binary, aperiodic definition to the signed symmetry test.
The disjunction inside Extra is exactly the three external enumerations. -/
namespace Affine85
open Golay GolaySelector FromGolay OddAffineSymmetry
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

def pos (i : R) : ℕ := (i+42).val

def anti (x : Row) (i : R) : Bool :=
  decide (x (pos i) * x (pos i + 85) = -1)

def fold (s : Coefficients) (j : ℤ) :=
  period 170 s j ^^ period 170 s (j+85)

def centered (s : Coefficients) (i : R) := fold s (pos i)

private theorem neg_pos : ∀ i : R, pos (-i)=84-pos i := by
  decide +kernel

private theorem short (i : R) : pos i<85 := (i+42).val_lt

private theorem fold_at (s : Coefficients) (i : R) :
    centered s i = (s (pos i) ^^ s (pos i+85)) := by
  have h:=short i
  unfold centered fold period
  rw [show ((↑(pos i) : ℤ) % (↑(170:ℕ) : ℤ)).toNat=pos i by omega,
      show ((↑(pos i)+85 : ℤ) % (↑(170:ℕ) : ℤ)).toNat=pos i+85 by omega]

private theorem bits (u v a b c d : ℤ)
    (hu : u=1 ∨ u= -1) (hv : v=1 ∨ v= -1)
    (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1)
    (hc : c=1 ∨ c= -1) (hd : d=1 ∨ d= -1) :
    ((decide (u=a) ^^ decide (v=b)) ^^ (decide (u=d) ^^ decide (v=c))) =
      (decide (a*b= -1) ^^ decide (c*d= -1)) := by
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> decide

theorem anti_eq (x y : Row) (hx : binary 170 x) (hy : binary 170 y) (i : R) :
    (centered (agree 170 x y) i ^^ centered (agree 170 x (reflect 170 y)) i)
      = difference (anti y) i := by
  have h:=short i
  rw [fold_at,fold_at]
  simp only [difference,anti,neg_pos,agree,show pos i < 170 by omega,
    show pos i+85 < 170 by omega,true_and,reflect,intReverse,
    if_pos (show pos i ≤ 170-1 by omega),if_pos (show pos i+85 ≤ 170-1 by omega),
    show 170-1-pos i=84-pos i+85 by omega, show 170-1-(pos i+85)=84-pos i by omega]
  exact bits _ _ _ _ _ _ (hx _ (by omega)) (hx _ (by omega)) (hy _ (by omega))
    (hy _ (by omega)) (hy _ (by omega)) (hy _ (by omega))

private lemma unequal (a b c d : ℤ) (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1)
    (hc : c=1 ∨ c= -1) (hd : d=1 ∨ d= -1) (ne : a*b≠c*d) :
    (decide (a*b= -1) ^^ decide (c*d= -1)) = true := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;>
    first | decide | exact (ne (by decide)).elim

theorem nonzero (x y : Row) (hx : binary 170 x) (hy : binary 170 y)
    (hc : complementary 170 x y) : ∃ i, difference (anti y) i = true := by
  obtain ⟨j,hj,h⟩ := FixedFoldObstruction.antipodal_asymmetry 85 (by decide)
    (by decide) x y hx hy hc
  let i := (j:R)-42
  have posi : pos i=j := by
    change ((j:R)-42+42).val=j
    rw [sub_add_cancel,ZMod.val_natCast,Nat.mod_eq_of_lt hj]
  refine ⟨i,?_⟩
  simp only [difference,anti,neg_pos,posi]
  exact unequal _ _ _ _ (hy _ (by omega)) (hy _ (by omega)) (hy _ (by omega))
    (hy _ (by omega)) h

private theorem fold_res (s : Coefficients) {i j : ℤ} (h : i%85=j%85) :
    fold s i=fold s j := by
  change (s (i%170).toNat ^^ s ((i+85)%170).toNat) =
    (s (j%170).toNat ^^ s ((j+85)%170).toNat)
  by_cases a : i%170=j%170
  · rw [a,show (i+85)%170=(j+85)%170 by omega]
  · rw [show i%170=(j+85)%170 by omega,show (i+85)%170=j%170 by omega,Bool.xor_comm]

variable {u b : ℤ} {e : Bool}

private lemma apply_centered (s : Coefficients)
    (cen : (2*b)%170=(u-1)%170) (h : Signed 170 s u b e) :
    Fixed (centered s) (u:R) := by
  intro i
  have hb : (u * 42 + b) % 85 = (42 : ℤ) % 85 := by omega
  have hz := (ZMod.intCast_eq_intCast_iff' (u*42+b) 42 85).mpr hb
  push_cast at hz
  have cast (k : R) : ((↑(pos k):ℤ):R) = k+42 := by
    rw [Int.cast_natCast,pos,ZMod.natCast_zmod_val]
  have eq : ((↑(pos ((u:R)*i)):ℤ):R) = ((u * (pos i:ℤ)+b:ℤ):R) := by
    rw [cast,Int.cast_add,Int.cast_mul,cast,mul_add,add_assoc,hz]
  have a := (ZMod.intCast_eq_intCast_iff' _ _ 85).mp eq
  have h₂ : (u*((↑(pos i):ℤ)+85)+b)%170=(u*(pos i:ℤ)+b+85)%170 := by
    rw [mul_add]
    omega
  have h₃ : period 170 s (u*(pos i:ℤ)+b+85)=period 170 s (u*((pos i:ℤ)+85)+b) := by
    change s ((u*(pos i:ℤ)+b+85)%170).toNat=s ((u*((pos i:ℤ)+85)+b)%170).toNat
    rw [h₂]
  unfold centered
  rw [fold_res _ a]
  unfold fold
  rw [h₃,h,h]
  cases e <;> simp

private theorem resolve {s : Coefficients} (p : AffinePerm 170 u b)
    (r : Rigid 170 s) (sgn : Signed 170 s u b e) {a : ℤ} {f : Bool}
    (model : Signed 170 s u a f) : b%170=a%170 ∧ e=f := by
  have hb := (offsets_unique 170 (by decide) s r u b a p.onto e f sgn model).symm
  refine ⟨hb,?_⟩
  have lhs := (sgn 0).symm
  have rhs := model 0
  simp only [mul_zero,zero_add,period,hb] at lhs rhs
  have g:=lhs.trans rhs
  have cancel (t e' f' : Bool) (h : (t ^^ e')=(t ^^ f')) : e'=f' := by
    cases t <;> cases e' <;> cases f' <;> first | rfl | contradiction
  exact cancel _ e f g

private lemma ident (s : Coefficients) (hu : u%170=1) :
    Signed 170 s u 0 false := by
  intro i
  change s ((u*i+0)%170).toNat = (s (i%170).toNat ^^ false)
  rw [add_zero,Int.mul_emod,hu,one_mul,Int.emod_emod]
  simp

private lemma mirror (x y : Row) (hx : binary 170 x) (hy : binary 170 y)
    (hc : complementary 170 x y) (hu : u%170=169) :
    Signed 170 (agree 170 x y) u (-1) true := by
  intro i
  have mod : (u*i+ -1)%170=(-1-i)%170 := by
    rw [show -1-i=(-1)*i+ -1 by ring,Int.add_emod (u*i),Int.add_emod ((-1)*i),
      Int.mul_emod u i,Int.mul_emod (-1) i,hu]
    rfl
  change agree 170 x y ((u*i+ -1)%170).toNat =
    (agree 170 x y (i%170).toNat ^^ true)
  let j := (i%170).toNat
  have hj : j < 170 := by unfold j; omega
  have hi : (-1-i)%170 = 169-(i%170) := by omega
  have eq : ((-1-i)%170).toNat = 170-1-j := by unfold j; omega
  have h := mirror_agreement 170 (by decide) x y hx hy hc j hj
  rw [mod,eq]
  change agree 170 x y (170-1-j) = (agree 170 x y j ^^ true)
  by_cases a : x j=y j
  · simp [agree,hj,a,h.mp a]
  · have b : x (170-1-j)=y (170-1-j) := by omega
    simp [agree,hj,a,b,show 170-1-j<170 by omega]

/-- The only alternatives to the three explicit tests are the identity
and reversal, acting on the selector by preservation and complementation. -/
theorem from_lags (x y : Row) (hx : binary 170 x) (hy : binary 170 y)
    (hc : complementary 170 x y) (p : AffinePerm 170 u b)
    (sym : Signed 170 (agree 170 x y) u b e ∨
           Signed 170 (agree 170 x (reflect 170 y)) u b e) :
    (u%170=1 ∧ b%170=0 ∧ e=false) ∨
    (u%170=169 ∧ b%170=169 ∧ e=true) ∨ Extra (difference (anti y)) := by
  have share:=shared_signed_affine 85 (by decide) (by decide) x y hx hy hc u b p e
  have hs : Signed 170 (agree 170 x y) u b e := sym.elim id share.mpr
  have ht := share.mp hs
  have cen : (2*b)%170=(u-1)%170 :=
    (original_affine 170 (by decide) (by decide) x y hx hy hc).1 u b e p.onto hs
  have fixed : Fixed (difference (anti y)) (u:R) := by
    intro i
    rw [←anti_eq x y hx hy,←anti_eq x y hx hy,
      apply_centered _ cen hs i,apply_centered _ cen ht i]
  have symm (i : R) : difference (anti y) (-i)=difference (anti y) i := by
    rw [difference,difference,neg_neg,Bool.xor_comm]
  have r := golay_agreement_rigid 170 (by decide) (by decide) x y hx hy hc
  rcases mult symm fixed with a|a|a
  · have v : u%85=(1:ℤ)%85 :=
      (ZMod.intCast_eq_intCast_iff' _ _ 85).mp (by simpa using a)
    have hu : u%170=1 := by omega
    exact .inl ⟨hu,resolve p r hs (ident _ hu)⟩
  · have v : u%85=(-1:ℤ)%85 :=
      (ZMod.intCast_eq_intCast_iff' _ _ 85).mp (by simpa using a)
    have hu : u%170=169 := by omega
    exact .inr (.inl ⟨hu,resolve p r hs (mirror x y hx hy hc hu)⟩)
  · exact .inr (.inr a)

#print axioms anti_eq
#print axioms nonzero
#print axioms from_lags
end Affine85
