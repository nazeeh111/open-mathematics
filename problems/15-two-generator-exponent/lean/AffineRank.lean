import Std
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

namespace AffineRank

abbrev F4 := BitVec 2
abbrev Column := BitVec 4
abbrev Matrix := BitVec 8
abbrev Parameter := BitVec 6

def fm (a b : F4) : F4 :=
  let a0 := a.getLsbD 0
  let a1 := a.getLsbD 1
  let b0 := b.getLsbD 0
  let b1 := b.getLsbD 1
  BitVec.ofBool (Bool.xor (Bool.xor (a0 && b1) (a1 && b0)) (a1 && b1)) ++
    BitVec.ofBool (Bool.xor (a0 && b0) (a1 && b1))

def x0 (x : Column) : F4 := x.extractLsb' 0 2
def x1 (x : Column) : F4 := x.extractLsb' 2 2
def cpack (a b : F4) : Column := b ++ a
def a00 (x : Matrix) : F4 := x.extractLsb' 0 2
def a01 (x : Matrix) : F4 := x.extractLsb' 2 2
def a10 (x : Matrix) : F4 := x.extractLsb' 4 2
def a11 (x : Matrix) : F4 := x.extractLsb' 6 2
def pack (a b c d : F4) : Matrix := d ++ c ++ b ++ a

def det (x : Matrix) : F4 := fm (a00 x) (a11 x) ^^^ fm (a01 x) (a10 x)

def act (g : Matrix) (x : Column) : Column :=
  cpack (fm (a00 g) (x0 x) ^^^ fm (a01 g) (x1 x))
        (fm (a10 g) (x0 x) ^^^ fm (a11 g) (x1 x))

def mm (g h : Matrix) : Matrix :=
  let left := act g (cpack (a00 h) (a10 h))
  let right := act g (cpack (a01 h) (a11 h))
  pack (x0 left) (x0 right) (x1 left) (x1 right)

def smul (k : F4) (x : Column) : Column := cpack (fm k (x0 x)) (fm k (x1 x))

def c1 (m : Matrix) : Column := cpack (a00 m) (a10 m)
def c2 (m : Matrix) : Column := cpack (a01 m) (a11 m)
def lin (k l : F4) (m : Matrix) : Column := smul k (c1 m) ^^^ smul l (c2 m)

def oneMat : Matrix := 65
def adj (g : Matrix) : Matrix := pack (a11 g) (a01 g) (a10 g) (a00 g)

def square (a : F4) : F4 := fm a a

def exceptional (g : Matrix) : Column :=
  cpack (square (fm (a00 g) (a01 g))) (square (fm (a10 g) (a11 g)))

def deriv (p : Parameter) (g : Matrix) : Column :=
  let u := p.extractLsb' 0 4
  u ^^^ act g u ^^^ smul (p.extractLsb' 4 2) (exceptional g)


/- The following scalar table identities reduce on four inputs per slot.
All matrix identities below are built from these identities in the kernel. -/
local infixl:75 " ⊙ " => fm

theorem fm_assoc : ∀ a b c : F4, a ⊙ b ⊙ c = a ⊙ (b ⊙ c) := by decide +kernel
theorem fm_comm : ∀ a b : F4, a ⊙ b = b ⊙ a := by decide +kernel
local instance : Std.Associative fm := ⟨fm_assoc⟩
local instance : Std.Commutative fm := ⟨fm_comm⟩

theorem fm_add : ∀ a b c : F4, a ⊙ (b ^^^ c) = a ⊙ b ^^^ a ⊙ c := by decide +kernel
theorem add_fm : ∀ a b c : F4, (a ^^^ b) ⊙ c = a ⊙ c ^^^ b ⊙ c := by decide +kernel
theorem fm_z : ∀ a : F4, a ⊙ 0 = 0 := by decide +kernel
theorem z_fm : ∀ a : F4, 0 ⊙ a = 0 := by decide +kernel
theorem fm_u : ∀ a : F4, a ⊙ 1 = a := by decide +kernel
theorem u_fm : ∀ a : F4, 1 ⊙ a = a := by decide +kernel
theorem sq_add : ∀ a b : F4, square (a ^^^ b) = square a ^^^ square b := by decide +kernel
theorem sq_mul : ∀ a b : F4, square (a ⊙ b) = square a ⊙ square b := by decide +kernel
theorem sq_sq : ∀ a : F4, square (a ⊙ a) = a := by decide +kernel

theorem append_lo {n m : Nat} (x : BitVec n) (y : BitVec m) :
    (x ++ y).extractLsb' 0 m = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, BitVec.getLsbD_append]

theorem append_hi {n m : Nat} (x : BitVec n) (y : BitVec m) :
    (x ++ y).extractLsb' m n = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, BitVec.getLsbD_append, show ¬m+i<m by omega]

theorem xor_append {n m : Nat} (x z : BitVec n) (y w : BitVec m) :
    (x ++ y) ^^^ (z ++ w) = (x ^^^ z) ++ (y ^^^ w) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  by_cases h : i < m <;> simp [BitVec.getLsbD_append, h]

theorem xor_get {n : Nat} (x y : BitVec n) (i w : Nat) :
    (x ^^^ y).extractLsb' i w = x.extractLsb' i w ^^^ y.extractLsb' i w := by
  apply BitVec.eq_of_getLsbD_eq
  intro j h
  simp [h]

theorem x0_c (a b : F4) : x0 (cpack a b) = a := append_lo b a
theorem x1_c (a b : F4) : x1 (cpack a b) = b := append_hi b a
theorem c_xor (a b c d : F4) : cpack a b ^^^ cpack c d = cpack (a ^^^ c) (b ^^^ d) :=
  xor_append b d a c
theorem c_eta : ∀ v : Column, cpack (x0 v) (x1 v) = v := by decide +kernel

theorem p00 (a b c d : F4) : a00 (pack a b c d) = a :=
  append_lo _ _
theorem p01 (a b c d : F4) : a01 (pack a b c d) = b := by
  unfold a01 pack
  rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
  exact append_lo _ _
theorem p10 (a b c d : F4) : a10 (pack a b c d) = c := by
  unfold a10 pack
  rw [BitVec.extractLsb'_append_eq_of_le (by decide), BitVec.extractLsb'_append_eq_of_le (by decide)]
  exact append_lo _ _
theorem p11 (a b c d : F4) : a11 (pack a b c d) = d := by
  unfold a11 pack
  rw [BitVec.extractLsb'_append_eq_of_le (by decide), BitVec.extractLsb'_append_eq_of_le (by decide)]
  exact append_hi _ _
theorem p_eta : ∀ m : Matrix, pack (a00 m) (a01 m) (a10 m) (a11 m) = m := by decide +kernel

theorem x0_add (x y : Column) : x0 (x ^^^ y) = x0 x ^^^ x0 y := xor_get _ _ _ _
theorem x1_add (x y : Column) : x1 (x ^^^ y) = x1 x ^^^ x1 y := xor_get _ _ _ _

theorem det_expand (a b c d e f g h : F4) :
    (a ⊙ e ^^^ b ⊙ g) ⊙ (c ⊙ f ^^^ d ⊙ h) ^^^
    (a ⊙ f ^^^ b ⊙ h) ⊙ (c ⊙ e ^^^ d ⊙ g) =
    (a ⊙ d ^^^ b ⊙ c) ⊙ (e ⊙ h ^^^ f ⊙ g) := by
  let r := a ⊙ c ⊙ e ⊙ f ^^^ b ⊙ d ⊙ g ⊙ h
  symm
  calc
    _ = ((a ⊙ d ^^^ b ⊙ c) ⊙ (e ⊙ h ^^^ f ⊙ g)) ^^^ (r ^^^ r) := by simp
    _ = _ := by
      unfold r
      simp only [fm_add, add_fm]
      ac_rfl

theorem determinant_mul (g h : Matrix) : det (mm g h) = fm (det g) (det h) := by
  simp only [det, mm, act, p00, p01, p10, p11, x0_c, x1_c]
  exact det_expand _ _ _ _ _ _ _ _

theorem act_mul (g h : Matrix) (x : Column) :
    act (mm g h) x = act g (act h x) := by
  simp only [mm, act, p00, p01, p10, p11, x0_c, x1_c, fm_add, add_fm]
  congr 1 <;> ac_rfl

theorem act_xor (g : Matrix) (x y : Column) :
    act g (x ^^^ y) = act g x ^^^ act g y := by
  simp only [act, x0_add, x1_add, fm_add, c_xor]
  congr 1 <;> ac_rfl

theorem act_smul (g : Matrix) (k : F4) (x : Column) :
    act g (smul k x) = smul k (act g x) := by
  simp only [act, smul, x0_c, x1_c, fm_add]
  congr 1 <;> ac_rfl

theorem smul_xor (k : F4) (x y : Column) :
    smul k (x ^^^ y) = smul k x ^^^ smul k y := by
  simp only [smul, x0_add, x1_add, fm_add, c_xor]

private theorem row_cocycle (a b e f g h : F4) (hh : e ⊙ h ^^^ f ⊙ g = 1) :
    square ((a ⊙ e ^^^ b ⊙ g) ⊙ (a ⊙ f ^^^ b ⊙ h)) =
      square (a ⊙ b) ^^^ (a ⊙ square (e ⊙ f) ^^^ b ⊙ square (g ⊙ h)) := by
  have hh' : (a ⊙ e ^^^ b ⊙ g) ⊙ (a ⊙ f ^^^ b ⊙ h) =
      (a ⊙ b) ⊙ (e ⊙ h ^^^ f ⊙ g) ^^^
      ((a ⊙ a) ⊙ (e ⊙ f) ^^^ (b ⊙ b) ⊙ (g ⊙ h)) := by
    simp only [fm_add, add_fm]
    ac_rfl
  rw [hh',hh,fm_u,sq_add,sq_add,sq_mul (a ⊙ a),sq_mul (b ⊙ b),sq_sq,sq_sq]

theorem exceptional_cocycle (g h : Matrix) (_hg : det g = 1) (hh : det h = 1) :
    exceptional (mm g h) = exceptional g ^^^ act g (exceptional h) := by
  simp only [exceptional, mm, act, p00, p01, p10, p11, x0_c, x1_c, c_xor]
  exact congrArg₂ cpack (row_cocycle _ _ _ _ _ _ hh) (row_cocycle _ _ _ _ _ _ hh)

theorem cocycle (p : Parameter) (g h : Matrix) (hg : det g = 1) (hh : det h = 1) :
    deriv p (mm g h) = deriv p g ^^^ act g (deriv p h) := by
  simp only [deriv, act_mul, exceptional_cocycle g h hg hh, act_xor, act_smul, smul_xor]
  let r := act g (p.extractLsb' 0 4)
  symm
  calc
    _ = _ ^^^ _ := by
      exact show _ = (((p.extractLsb' 0 4 ^^^ act g (act h (p.extractLsb' 0 4))) ^^^
        (smul (p.extractLsb' 4 2) (exceptional g) ^^^ smul (p.extractLsb' 4 2) (act g (exceptional h))))) ^^^
          (r ^^^ r) from by unfold r; ac_rfl
    _ = _ := by simp

theorem col1_mul (g h : Matrix) : c1 (mm g h) = act g (c1 h) := by
  simp only [mm, c1, p00, p10, c_eta]

theorem col2_mul (g h : Matrix) : c2 (mm g h) = act g (c2 h) := by
  simp only [mm, c2, p01, p11, c_eta]

theorem col1_xor (g h : Matrix) : c1 (g ^^^ h) = c1 g ^^^ c1 h := by
  simp only [c1, a00, a10, xor_get, c_xor]

theorem col2_xor (g h : Matrix) : c2 (g ^^^ h) = c2 g ^^^ c2 h := by
  simp only [c2, a01, a11, xor_get, c_xor]

theorem lin_add (k l : F4) (m n : Matrix) :
    lin k l (m ^^^ n) = lin k l m ^^^ lin k l n := by
  simp only [lin, col1_xor, col2_xor, smul_xor]
  ac_rfl

theorem lin_mul (k l : F4) (g m : Matrix) :
    lin k l (mm g m) = act g (lin k l m) := by
  simp only [lin, col1_mul, col2_mul, act_smul, act_xor]

theorem lin_witness : ∀ k l : F4, k ≠ 0 ∨ l ≠ 0 →
    lin k l (if k = 0 then 4 else 1) ≠ 0 := by decide +kernel

theorem deriv_one : ∀ p : Parameter, deriv p oneMat = 0 := by decide +kernel
abbrev Evaluations := BitVec 8

def ev (p : Parameter) (g h : Matrix) : Evaluations := deriv p h ++ deriv p g

def escale (k : F4) (x : Evaluations) : Evaluations :=
  smul k (x.extractLsb' 4 4) ++ smul k (x.extractLsb' 0 4)

def pscale (k : F4) (p : Parameter) : Parameter :=
  fm k (p.extractLsb' 4 2) ++ smul k (p.extractLsb' 0 4)

def colEval (m n : Matrix) (right : Bool) : Evaluations :=
  if right then c2 n ++ c2 m else c1 n ++ c1 m


theorem deriv_detect : ∀ p : Parameter, p ≠ 0 →
    deriv p 69 ≠ 0 ∨ deriv p 73 ≠ 0 ∨ deriv p 81 ≠ 0 := by decide +kernel

theorem zero_act (g : Matrix) : act g 0 = 0 := by
  simp only [act, show x0 0 = 0 by rfl, show x1 0 = 0 by rfl, fm_z]
  rfl

theorem eval_zero (p : Parameter) (g h : Matrix) (hp : ev p g h = 0) :
    deriv p g = 0 ∧ deriv p h = 0 := by
  constructor
  · have eq := congrArg (fun x : Evaluations => x.extractLsb' 0 4) hp
    simpa only [ev,append_lo,show (0 : Evaluations).extractLsb' 0 4 = 0 by rfl] using eq
  · have eq := congrArg (fun x : Evaluations => x.extractLsb' 4 4) hp
    simpa only [ev,append_hi,show (0 : Evaluations).extractLsb' 4 4 = 0 by rfl] using eq

theorem escale_pack (k : F4) (u v : Column) :
    escale k (u ++ v) = smul k u ++ smul k v := by
  simp only [escale,append_hi,append_lo]

theorem xor_eval (x z y w : Column) :
    ((x ++ y : Evaluations) ^^^ (z ++ w : Evaluations)) =
      (x ^^^ z) ++ (y ^^^ w) := xor_append _ _ _ _

theorem matrix_eval (m n : Matrix) (k l : F4) :
    lin k l n ++ lin k l m =
      escale k (colEval m n false) ^^^ escale l (colEval m n true) := by
  simp [lin, colEval, escale_pack, xor_eval]

theorem smul_add_scalar (k l : F4) (x : Column) :
    smul (k ^^^ l) x = smul k x ^^^ smul l x := by
  simp only [smul, add_fm, c_xor]

theorem smul_twice (k l : F4) (x : Column) :
    smul k (smul l x) = smul (fm k l) x := by
  simp only [smul, fm_assoc, x0_c, x1_c]

theorem deriv_combine (k l : F4) (p q : Parameter) (g : Matrix) :
    smul k (deriv p g) ^^^ smul l (deriv q g) =
      deriv (pscale k p ^^^ pscale l q) g := by
  have low : (pscale k p ^^^ pscale l q).extractLsb' 0 4 =
      smul k (p.extractLsb' 0 4) ^^^ smul l (q.extractLsb' 0 4) := by
    simp only [pscale, xor_get, append_lo]
  have high : (pscale k p ^^^ pscale l q).extractLsb' 4 2 =
      fm k (p.extractLsb' 4 2) ^^^ fm l (q.extractLsb' 4 2) := by
    simp only [pscale, xor_get, append_hi]
  simp only [deriv, low, high, act_xor, act_smul, smul_xor, smul_add_scalar, smul_twice]
  ac_rfl

theorem combine (k l : F4) (p q : Parameter) (g h : Matrix) :
    escale k (ev p g h) ^^^ escale l (ev q g h) = ev (pscale k p ^^^ pscale l q) g h := by
  simp only [ev, escale_pack, xor_eval, deriv_combine]

theorem escale_twice (k l : F4) (x : Evaluations) :
    escale k (escale l x) = escale (fm k l) x := by
  simp only [escale, append_hi, append_lo, smul_twice]

theorem escale_xor (k : F4) (x y : Evaluations) :
    escale k (x ^^^ y) = escale k x ^^^ escale k y := by
  simp only [escale, xor_get, smul_xor, xor_eval]

theorem combine_cancel (k l a b : F4) (u v e : Evaluations) (zero : fm k a = fm l b) :
    escale k (u ^^^ escale a e) ^^^ escale l (v ^^^ escale b e) =
      escale k u ^^^ escale l v := by
  rw [escale_xor, escale_xor l, escale_twice, escale_twice, zero]
  calc
    _ = (escale k u ^^^ escale l v) ^^^
      (escale (fm l b) e ^^^ escale (fm l b) e) := by ac_rfl
    _ = _ := by simp

theorem elim_coefficients (a b : F4) :
    ∃ k l : F4, (k ≠ 0 ∨ l ≠ 0) ∧ fm k a = fm l b := by
  by_cases h : a = 0 ∧ b = 0
  · refine ⟨1, 0, Or.inl (by decide), ?_⟩
    rcases h with ⟨rfl, rfl⟩
    decide
  · refine ⟨b, a, ?_, ?_⟩
    · by_cases hb : b = 0
      · exact Or.inr (fun ha => h ⟨ha, hb⟩)
      · exact Or.inl hb
    · exact fm_comm _ _

theorem pscale_one : ∀ p : Parameter, pscale 1 p = p := by decide +kernel

theorem pscale_zero : ∀ p : Parameter, pscale 0 p = 0 := by decide +kernel

theorem escale_one : ∀ x : Evaluations, escale 1 x = x := by decide +kernel

theorem escale_zero (x : Evaluations) : escale 0 x = 0 := by
  simp only [escale, smul, z_fm]
  rfl

theorem escale_add_scalar (k l : F4) (x : Evaluations) :
    escale (k ^^^ l) x = escale k x ^^^ escale l x := by
  simp only [escale, smul_add_scalar, xor_eval]

theorem fm_inv : ∀ a : F4, a ≠ 0 → fm (square a) a = 1 := by decide +kernel

theorem ev_add (p q : Parameter) (g h : Matrix) :
    ev (p ^^^ q) g h = ev p g h ^^^ ev q g h := by
  simpa only [pscale_one, escale_one] using (combine 1 1 p q g h).symm

theorem ev_scale (k : F4) (p : Parameter) (g h : Matrix) :
    ev (pscale k p) g h = escale k (ev p g h) := by
  have hc := (combine k 0 p 0 g h).symm
  simp only [pscale_zero, escale_zero] at hc
  simpa using hc

private def bitEquiv (n : Nat) : BitVec n ≃ Fin (2^n) where
  toFun := BitVec.toFin
  invFun := BitVec.ofFin
  left_inv := BitVec.ofFin_toFin
  right_inv := BitVec.toFin_ofFin

local instance (n : Nat) : Fintype (BitVec n) :=
  Fintype.ofEquiv _ (bitEquiv n).symm

private theorem bit_card (n : Nat) : Fintype.card (BitVec n) = 2^n := by
  rw [Fintype.card_congr (bitEquiv n), Fintype.card_fin]

/-- A three-parameter evaluation either has a kernel or has a
one-dimensional complement in the four-dimensional evaluation space. -/
theorem pair_bad_or_spans (g h : Matrix) :
    (∃ p : Parameter, p ≠ 0 ∧ ev p g h = 0) ∨
    (∃ e : Evaluations, ∀ v : Evaluations, ∃ p : Parameter, ∃ a : F4,
        v = ev p g h ^^^ escale a e) := by
  classical
  by_cases deficient : ∃ p : Parameter, p ≠ 0 ∧ ev p g h = 0
  · exact Or.inl deficient
  right
  have ev_inj : Function.Injective (fun p => ev p g h) := by
    intro p q eq
    change ev p g h = ev q g h at eq
    have hz : ev (p ^^^ q) g h = 0 := by rw [ev_add, eq]; simp
    have hpq : p ^^^ q = 0 := by
      by_contra hn
      exact deficient ⟨p ^^^ q, hn, hz⟩
    exact BitVec.xor_eq_zero_iff.mp hpq
  have not_surj : ¬ Function.Surjective (fun p => ev p g h) := by
    intro hf
    have card := Fintype.card_le_of_surjective _ hf
    rw [bit_card, bit_card] at card
    omega
  rw [Function.Surjective, not_forall] at not_surj
  obtain ⟨e, outside⟩ := not_surj
  let f : Parameter × F4 → Evaluations := fun x => ev x.1 g h ^^^ escale x.2 e
  have hinj : Function.Injective f := by
    rintro ⟨p,a⟩ ⟨q,b⟩ eq
    change ev p g h ^^^ escale a e = ev q g h ^^^ escale b e at eq
    have hab : a = b := by
      by_contra different
      have nonzero : a ^^^ b ≠ 0 := fun hz => different (BitVec.xor_eq_zero_iff.mp hz)
      have hxor : ev (p ^^^ q) g h = escale (a ^^^ b) e := by
        rw [ev_add, escale_add_scalar]
        apply BitVec.xor_eq_zero_iff.mp
        calc
          _ = (ev p g h ^^^ escale a e) ^^^ (ev q g h ^^^ escale b e) := by ac_rfl
          _ = 0 := by rw [eq, BitVec.xor_self]; rfl
      apply outside
      refine ⟨pscale (square (a ^^^ b)) (p ^^^ q), ?_⟩
      rw [ev_scale, hxor, escale_twice, fm_inv _ nonzero, escale_one]
    have hpq : p = q := by
      apply ev_inj
      rw [hab] at eq
      exact (BitVec.xor_left_inj _).mp eq
    exact Prod.ext hpq hab
  have same_card : Fintype.card (Parameter × F4) = Fintype.card Evaluations := by
    rw [Fintype.card_prod, bit_card, bit_card, bit_card]
    decide
  have onto := hinj.surjective_of_fintype (Fintype.equivOfCardEq same_card)
  refine ⟨e, fun v => ?_⟩
  obtain ⟨⟨p,a⟩, hp⟩ := onto v
  exact ⟨p, a, hp.symm⟩

theorem pair_column_relation (m n g h : Matrix)
    (span : ∃ e : Evaluations, ∀ v : Evaluations, ∃ p : Parameter, ∃ a : F4,
      v = ev p g h ^^^ escale a e) :
    ∃ k l : F4, ∃ p : Parameter,
      (k ≠ 0 ∨ l ≠ 0) ∧ lin k l m = deriv p g ∧ lin k l n = deriv p h := by
  rcases span with ⟨e, span⟩
  rcases span (colEval m n false) with ⟨p, a, hp⟩
  rcases span (colEval m n true) with ⟨q, b, hq⟩
  rcases elim_coefficients a b with ⟨k, l, nonzero, cancel⟩
  have result := matrix_eval m n k l
  rw [hp, hq, combine_cancel k l a b _ _ _ cancel, combine] at result
  refine ⟨k, l, pscale k p ^^^ pscale l q, nonzero, ?_⟩
  unfold ev at result
  exact ⟨by simpa only [append_lo] using congrArg (fun x : Evaluations => x.extractLsb' 0 4) result,
    by simpa only [append_hi] using congrArg (fun x : Evaluations => x.extractLsb' 4 4) result⟩

abbrev Affine := Matrix × Matrix

def valid (g : Affine) : Prop := det g.2 = 1

def identity : Affine := (0, oneMat)

def mul (g h : Affine) : Affine := (g.1 ^^^ mm g.2 h.1, mm g.2 h.2)

def inv (g : Affine) : Affine := (mm (adj g.2) g.1, adj g.2)

theorem adj_det (g : Matrix) : det (adj g) = det g := by
  simp only [det, adj, p00, p01, p10, p11]
  rw [fm_comm (a11 g)]

theorem adj_mul (g : Matrix) (hg : det g = 1) : mm (adj g) g = oneMat := by
  simp only [mm, act, adj, p00, p01, p10, p11, x0_c, x1_c]
  unfold det at hg
  rw [fm_comm (a11 g) (a00 g), fm_comm (a10 g) (a01 g),
    fm_comm (a10 g) (a00 g), fm_comm (a11 g) (a01 g), hg,
    BitVec.xor_comm (fm (a01 g) (a10 g)),hg]
  simp only [BitVec.xor_self]
  rfl

theorem one_valid : valid identity := by
  change det oneMat = 1
  decide

theorem mul_valid (g h : Affine) (hg : valid g) (hh : valid h) :
    valid (mul g h) := by
  unfold valid at *
  change det (mm g.2 h.2) = _
  rw [determinant_mul, hg, hh]
  decide

theorem inv_valid (g : Affine) (hg : valid g) : valid (inv g) := by
  unfold valid at *
  change det (adj g.2) = _
  rw [adj_det, hg]

theorem inverse_cocycle (p : Parameter) (g : Matrix) (hg : det g = 1) :
    deriv p (adj g) = act (adj g) (deriv p g) := by
  have h := cocycle p (adj g) g ((adj_det g).trans hg) hg
  rw [adj_mul g hg, deriv_one] at h
  exact BitVec.xor_eq_zero_iff.mp h.symm

theorem column_ext (g h : Matrix) (h1 : c1 g = c1 h) (h2 : c2 g = c2 h) : g = h := by
  have fid (x : Matrix) : pack (x0 (c1 x)) (x0 (c2 x)) (x1 (c1 x)) (x1 (c2 x)) = x := by
    simp only [c1,c2,x0_c,x1_c,p_eta]
  exact (fid g).symm.trans (by rw [h1,h2,fid])

theorem mm_assoc (g h j : Matrix) : mm (mm g h) j = mm g (mm h j) := by
  apply column_ext
  · simp only [col1_mul, act_mul]
  · simp only [col2_mul, act_mul]

theorem mm_xor (g h j : Matrix) : mm g (h ^^^ j) = mm g h ^^^ mm g j := by
  apply column_ext
  · simp only [col1_mul, col1_xor, act_xor]
  · simp only [col2_mul, col2_xor, act_xor]

theorem f4_zero_xor (a : F4) : 0 ^^^ a = a := BitVec.zero_xor
theorem f4_xor_zero (a : F4) : a ^^^ 0 = a := BitVec.xor_zero

theorem mm_one (g : Matrix) : mm g oneMat = g := by
  simp only [mm, act, x0_c, x1_c, show a00 oneMat = 1 by rfl, show a01 oneMat = 0 by rfl,
    show a10 oneMat = 0 by rfl, show a11 oneMat = 1 by rfl, fm_u, fm_z, f4_xor_zero,
    f4_zero_xor, p_eta]

theorem one_mm (g : Matrix) : mm oneMat g = g := by
  simp only [mm, act, x0_c, x1_c, show a00 oneMat = 1 by rfl, show a01 oneMat = 0 by rfl,
    show a10 oneMat = 0 by rfl, show a11 oneMat = 1 by rfl, u_fm, z_fm, f4_xor_zero,
    f4_zero_xor, p_eta]

theorem mm_zero (g : Matrix) : mm g 0 = 0 := by
  simp only [mm, act, x0_c,x1_c, show a00 0 = 0 by rfl, show a01 0 = 0 by rfl,
    show a10 0 = 0 by rfl, show a11 0 = 0 by rfl, fm_z, BitVec.xor_zero]
  rfl

/-- The encoded group of determinant-one affine matrices. -/
def Q := {g : Affine // valid g}

instance : Group Q where
  mul g h := ⟨mul g.val h.val, mul_valid _ _ g.property h.property⟩
  one := ⟨identity, one_valid⟩
  inv g := ⟨inv g.val, inv_valid _ g.property⟩
  mul_assoc g h j := by
    apply Subtype.ext
    apply Prod.ext
    · change (g.val.1 ^^^ mm g.val.2 h.val.1) ^^^ mm (mm g.val.2 h.val.2) j.val.1 =
        g.val.1 ^^^ mm g.val.2 (h.val.1 ^^^ mm h.val.2 j.val.1)
      rw [mm_xor, mm_assoc]
      exact BitVec.xor_assoc _ _ _
    · exact mm_assoc _ _ _
  one_mul g := by
    apply Subtype.ext
    apply Prod.ext
    · change 0 ^^^ mm oneMat g.val.1 = g.val.1
      simp [one_mm]
    · exact one_mm _
  mul_one g := by
    apply Subtype.ext
    apply Prod.ext
    · change g.val.1 ^^^ mm g.val.2 0 = g.val.1
      rw [mm_zero]
      simp
    · exact mm_one _
  inv_mul_cancel g := by
    apply Subtype.ext
    apply Prod.ext
    · change mm (adj g.val.2) g.val.1 ^^^ mm (adj g.val.2) g.val.1 = 0
      simp
    · exact adj_mul _ g.property

structure ClosedPredicate (g h : Affine) where
  holds : Affine → Prop
  one_mem : holds identity
  mul_mem : ∀ x y, valid x → valid y → holds x → holds y → holds (mul x y)
  inv_mem : ∀ x, valid x → holds x → holds (inv x)
  left_mem : holds g
  right_mem : holds h
  outside : Affine
  outside_valid : valid outside
  outside_not_mem : ¬ holds outside

theorem affine_closed_predicate (g h : Affine) :
    Nonempty (ClosedPredicate g h) := by
  rcases pair_bad_or_spans g.2 h.2 with deficient | span
  · rcases deficient with ⟨p, hp, he⟩
    have contains := eval_zero p g.2 h.2 he
    have escape : ∃ s : Matrix, det s = 1 ∧ deriv p s ≠ 0 := by
      rcases deriv_detect p hp with hs | hs | hs
      · exact ⟨69, by decide, hs⟩
      · exact ⟨73, by decide, hs⟩
      · exact ⟨81, by decide, hs⟩
    rcases escape with ⟨s, hs, ds⟩
    let P : Affine → Prop := fun y => deriv p y.2 = 0
    have oneP : P identity := deriv_one p
    have mulP : ∀ x y, valid x → valid y → P x → P y → P (mul x y) := by
      intro x y xv yv hx hy
      change deriv p (mm x.2 y.2) = 0
      change deriv p x.2 = 0 at hx
      change deriv p y.2 = 0 at hy
      rw [cocycle p x.2 y.2 xv yv, hx, hy, zero_act]
      decide
    have invP : ∀ x, valid x → P x → P (inv x) := by
      intro x xv hx
      change deriv p x.2 = 0 at hx
      change deriv p (adj x.2) = 0
      rw [inverse_cocycle p x.2 xv, hx, zero_act]
    exact ⟨⟨P, oneP, mulP, invP, contains.1, contains.2, (0,s), hs, ds⟩⟩
  · rcases pair_column_relation g.1 h.1 g.2 h.2 span with ⟨k,l,p,kl,hg,hh⟩
    let P : Affine → Prop := fun y => lin k l y.1 = deriv p y.2
    let z : Affine := (if k = 0 then 4 else 1, oneMat)
    have oneP : P identity := by
      change lin k l 0 = deriv p oneMat
      rw [deriv_one]
      simp only [lin, smul, show x0 (c1 0) = 0 by rfl, show x0 (c2 0) = 0 by rfl,
        show x1 (c1 0) = 0 by rfl, show x1 (c2 0) = 0 by rfl, fm_z, BitVec.xor_self]
      rfl
    have mulP : ∀ x y, valid x → valid y → P x → P y → P (mul x y) := by
      intro x y xv yv hx hy
      change lin k l x.1 = deriv p x.2 at hx
      change lin k l y.1 = deriv p y.2 at hy
      change lin k l (x.1 ^^^ mm x.2 y.1) = deriv p (mm x.2 y.2)
      rw [lin_add, lin_mul, hx, hy, cocycle p x.2 y.2 xv yv]
    have invP : ∀ x, valid x → P x → P (inv x) := by
      intro x xv hx
      change lin k l x.1 = deriv p x.2 at hx
      change lin k l (mm (adj x.2) x.1) = deriv p (adj x.2)
      rw [lin_mul, hx, inverse_cocycle p x.2 xv]
    have hz : ¬ P z := by
      intro hm
      change lin k l (if k = 0 then 4 else 1) = deriv p oneMat at hm
      exact lin_witness k l kl (hm.trans (deriv_one p))
    exact ⟨⟨P, oneP, mulP, invP, hg, hh, z, one_valid, hz⟩⟩

/-- No pair generates the full affine group with the encoded matrix operations. -/
theorem no_generating_pair (g h : Q) : Subgroup.closure ({g, h} : Set Q) ≠ ⊤ := by
  obtain ⟨P⟩ := affine_closed_predicate g.val h.val
  let H : Subgroup Q :=
    { carrier := {x | P.holds x.val}
      one_mem' := P.one_mem
      mul_mem' := fun {x y} hx hy => P.mul_mem _ _ x.property y.property hx hy
      inv_mem' := fun {x} hx => P.inv_mem _ x.property hx }
  have le : Subgroup.closure ({g, h} : Set Q) ≤ H := by
    apply (Subgroup.closure_le H).mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact P.left_mem
    · have hx' := Set.mem_singleton_iff.mp hx
      subst x
      exact P.right_mem
  intro he
  have hm : (⟨P.outside, P.outside_valid⟩ : Q) ∈ H := le (he.symm ▸ Subgroup.mem_top _)
  exact P.outside_not_mem hm

#print axioms no_generating_pair

end AffineRank
