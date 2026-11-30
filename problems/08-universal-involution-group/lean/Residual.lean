import Universal

namespace UniversalInvolutionGroup

/-- The group laws used for conjugation and normal closure, independently of
the square-one pair law. -/
structure GroupLaws (A : Type u) where
  one : A
  mul : A → A → A
  inv : A → A
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  oneMul : ∀ x, mul one x = x
  mulOne : ∀ x, mul x one = x
  invMul : ∀ x, mul (inv x) x = one
  mulInv : ∀ x, mul x (inv x) = one

def Model.groupLaws (M : Model n A) : GroupLaws A :=
  ⟨M.one, M.mul, M.inv, M.assoc, M.oneMul, M.mulOne, M.invMul, M.mulInv⟩

namespace GroupLaws

variable (G : GroupLaws A)

local infixr:70 " * " => G.mul

def conj (t g : A) : A := G.inv g * t * g

def comm (x y : A) : A := G.inv x * G.inv y * x * y

def Commutes (x y : A) : Prop := x * y = y * x

theorem inverse_unique {x y : A} (h : x * y = G.one) : G.inv x = y := by
  calc
    G.inv x = G.inv x * G.one := (G.mulOne _).symm
    _ = G.inv x * x * y := congrArg (G.mul (G.inv x)) h.symm
    _ = y := by rw [← G.assoc, G.invMul, G.oneMul]

theorem inv_inv (x : A) : G.inv (G.inv x) = x :=
  G.inverse_unique (G.invMul x)

theorem inv_mul (x y : A) : G.inv (x * y) = G.inv y * G.inv x := by
  apply G.inverse_unique
  simp only [G.assoc, ← G.assoc y, G.mulInv, G.oneMul]

theorem conj_mul (x y g : A) : G.conj (x * y) g = G.conj x g * G.conj y g := by
  unfold conj
  simp only [G.assoc, ← G.assoc g, G.mulInv, G.oneMul]

theorem conj_one (g : A) : G.conj G.one g = G.one := by
  unfold conj
  rw [G.oneMul, G.invMul]

theorem conj_comp (x h g : A) : G.conj (G.conj x h) g = G.conj x (h * g) := by
  unfold conj
  rw [G.inv_mul]
  simp only [G.assoc]

theorem conj_inv_cancel (h g : A) : (h * G.inv g) * g = h := by
  rw [G.assoc, G.invMul, G.mulOne]

theorem commutes_conj {x y : A} (h : G.Commutes x y) (g : A) :
    G.Commutes (G.conj x g) (G.conj y g) := by
  unfold Commutes at *
  rw [← G.conj_mul, ← G.conj_mul, h]

theorem conjugates_commute {t : A}
    (h : ∀ g, G.Commutes t (G.conj t g)) (g k : A) :
    G.Commutes (G.conj t g) (G.conj t k) := by
  have hc := G.commutes_conj (h (k * G.inv g)) g
  rwa [G.conj_comp, G.conj_inv_cancel] at hc

theorem commutes_mul {x y z : A} (hxy : G.Commutes x y) (hxz : G.Commutes x z) :
    G.Commutes x (y * z) := by
  unfold Commutes at *
  rw [← G.assoc, hxy, G.assoc, hxz, ← G.assoc]

theorem commutes_inv {x y : A} (h : G.Commutes x y) :
    G.Commutes x (G.inv y) := by
  unfold Commutes at *
  calc
    x * G.inv y = G.inv y * (y * x) * G.inv y := by
      rw [G.assoc y, ← G.assoc (G.inv y) y, G.invMul, G.oneMul]
    _ = G.inv y * (x * y) * G.inv y := by rw [← h]
    _ = G.inv y * x := by rw [G.assoc x, G.mulInv, G.mulOne]

theorem conj_inv (t g : A) : G.conj (G.inv t) g = G.inv (G.conj t g) := by
  symm
  apply G.inverse_unique
  rw [← G.conj_mul, G.mulInv, G.conj_one]

theorem comm_eq_one_iff {x y : A} : G.comm x y = G.one ↔ G.Commutes x y := by
  have hh : G.comm x y = G.inv (y * x) * (x * y) := by
    rw [G.inv_mul, G.assoc]
    rfl
  rw [hh]
  constructor
  · intro h
    exact (G.inverse_unique h).symm.trans (G.inv_inv (y * x))
  · intro h
    unfold Commutes at h
    rw [h, G.invMul]

/-- Products of conjugates and their inverses. -/
inductive InNormalClosure (t : A) : A → Prop where
  | one : InNormalClosure t G.one
  | conjugate (g : A) : InNormalClosure t (G.conj t g)
  | mul : InNormalClosure t x → InNormalClosure t y → InNormalClosure t (x * y)
  | inv : InNormalClosure t x → InNormalClosure t (G.inv x)

theorem closure_conjugation {t x : A} (hx : G.InNormalClosure t x) (g : A) :
    G.InNormalClosure t (G.conj x g) := by
  induction hx with
  | one => rw [G.conj_one]; exact .one
  | conjugate h => rw [G.conj_comp]; exact .conjugate (h * g)
  | mul _ _ ha hb => rw [G.conj_mul]; exact .mul ha hb
  | inv _ ha => rw [G.conj_inv]; exact .inv ha

theorem commutes_closure {x t : A} (h : ∀ g, G.Commutes x (G.conj t g))
    {y : A} (hy : G.InNormalClosure t y) : G.Commutes x y := by
  induction hy with
  | one => exact (G.mulOne _).trans (G.oneMul _).symm
  | conjugate g => exact h g
  | mul _ _ ha hb => exact G.commutes_mul ha hb
  | inv _ ha => exact G.commutes_inv ha

theorem normal_closure_abelian {t x y : A}
    (h : ∀ g, G.Commutes t (G.conj t g))
    (hx : G.InNormalClosure t x) (hy : G.InNormalClosure t y) :
    G.Commutes x y :=
  G.commutes_closure
    (fun g => (G.commutes_closure (G.conjugates_commute h g) hx).symm) hy

theorem normal_closure_abelian_of_vanishing {t x y : A}
    (h : ∀ g, G.comm t (G.conj t g) = G.one)
    (hx : G.InNormalClosure t x) (hy : G.InNormalClosure t y) :
    G.Commutes x y :=
  G.normal_closure_abelian (fun g => G.comm_eq_one_iff.mp (h g)) hx hy

theorem conj_square_one {t : A} (ht : square G.mul t = G.one) (g : A) :
    square G.mul (G.conj t g) = G.one := by
  unfold square at *
  rw [← G.conj_mul, ht, G.conj_one]

theorem comm_eq_square {x y : A} (hx : square G.mul x = G.one)
    (hy : square G.mul y = G.one) :
    G.comm x y = square G.mul (x * y) := by
  unfold comm square
  rw [G.inverse_unique hx, G.inverse_unique hy, G.assoc]

/-- The square of a product of commuting elements factors into their squares. -/
theorem square_mul_of_commutes {x y : A} (h : G.Commutes x y) :
    square G.mul (x * y) = square G.mul x * square G.mul y := by
  unfold Commutes at h
  unfold square
  calc
    (x * y) * (x * y) = x * (y * x) * y := by simp only [G.assoc]
    _ = x * (x * y) * y := by rw [h]
    _ = (x * x) * (y * y) := by simp only [G.assoc]

/-- This identity uses the two square-one hypotheses and the group laws. -/
theorem fourth_product_eq_comm_square {x y : A} (hx : square G.mul x = G.one)
    (hy : square G.mul y = G.one) :
    fourth G.mul (x * y) = square G.mul (G.comm x y) :=
  congrArg (square G.mul) (G.comm_eq_square hx hy).symm

/-- A square-one tail changes the square but preserves the fourth power
if it commutes with the original square. -/
theorem fourth_eq_of_square_tail {x y t : A}
    (hs : square G.mul y = square G.mul x * t)
    (hc : G.Commutes (square G.mul x) t) (ht : square G.mul t = G.one) :
    fourth G.mul y = fourth G.mul x := by
  unfold fourth
  rw [hs, G.square_mul_of_commutes hc, ht, G.mulOne]

/-- The same tail comparison directly in terms of two square-one pairs. -/
theorem fourth_pair_eq_of_comm_tail {x y x' y' t : A}
    (hx : square G.mul x = G.one) (hy : square G.mul y = G.one)
    (hx' : square G.mul x' = G.one) (hy' : square G.mul y' = G.one)
    (hs : G.comm x' y' = G.comm x y * t)
    (hc : G.Commutes (G.comm x y) t) (ht : square G.mul t = G.one) :
    fourth G.mul (x' * y') = fourth G.mul (x * y) := by
  apply G.fourth_eq_of_square_tail _ _ ht
  · simpa only [G.comm_eq_square hx hy, G.comm_eq_square hx' hy'] using hs
  · simpa only [G.comm_eq_square hx hy] using hc

/-- A square-one conjugator gives the fourth-power formula for the
commutator of a square-one element and its conjugate. -/
theorem comm_self_conj_eq_fourth {x g : A} (hx : square G.mul x = G.one)
    (hg : square G.mul g = G.one) :
    G.comm x (G.conj x g) = fourth G.mul (x * g) := by
  rw [G.comm_eq_square hx (G.conj_square_one hx g)]
  unfold fourth
  apply congrArg (square G.mul)
  unfold conj square
  rw [G.inverse_unique hg, G.assoc]

end GroupLaws

/-- An involution commutes with its conjugate by an involution. -/
theorem Model.commutes_self_conj_of_square_one (M : Model n A) {x g : A}
    (hx : square M.mul x = M.one) (hg : square M.mul g = M.one) :
    M.groupLaws.Commutes x (M.groupLaws.conj x g) :=
  M.groupLaws.comm_eq_one_iff.mp
    ((M.groupLaws.comm_self_conj_eq_fourth hx hg).trans (M.pair x g hx hg))

/-- Conjugating a square-one element by two commuting square-one elements
gives a commuting pair. -/
theorem Model.conjugates_commute_of_commuting_square_one (M : Model n A)
    {x e f : A} (hx : square M.mul x = M.one)
    (he : square M.mul e = M.one) (hf : square M.mul f = M.one)
    (hef : M.groupLaws.Commutes e f) :
    M.groupLaws.Commutes (M.groupLaws.conj x e) (M.groupLaws.conj x f) := by
  let G := M.groupLaws
  have hfe : G.Commutes f e := hef.symm
  have hs : square G.mul (G.mul f e) = G.one := by
    rw [G.square_mul_of_commutes hfe]
    change M.mul (square M.mul f) (square M.mul e) = M.one
    rw [hf, he, M.mulOne]
  have hc := G.commutes_conj (M.commutes_self_conj_of_square_one hx hs) e
  change G.Commutes (G.conj x e) (G.conj (G.conj x (G.mul f e)) e) at hc
  have hcancel : G.mul (G.mul f e) e = f := by
    rw [G.assoc]
    change M.mul f (square M.mul e) = f
    rw [he, M.mulOne]
  rwa [G.conj_comp, hcancel] at hc

/-- Each entry of the list is an independent conjugator. -/
def residualWord (G : GroupLaws A) (a : A) (conjugators : List A) : A :=
  conjugators.foldl (fun t g => G.comm t (G.conj t g)) a

theorem residualWord_append (G : GroupLaws A) (a : A) (conjugators : List A) (g : A) :
    residualWord G a (conjugators ++ [g]) =
      G.comm (residualWord G a conjugators) (G.conj (residualWord G a conjugators) g) := by
  rw [residualWord, List.foldl_append]
  rfl

theorem residualWord_normal_closure_abelian (G : GroupLaws A) (a : A)
    (conjugators : List A)
    (h : ∀ g, residualWord G a (conjugators ++ [g]) = G.one)
    {x y : A}
    (hx : G.InNormalClosure (residualWord G a conjugators) x)
    (hy : G.InNormalClosure (residualWord G a conjugators) y) :
    G.Commutes x y :=
  G.normal_closure_abelian_of_vanishing
    (fun g => (residualWord_append G a conjugators g).symm.trans (h g)) hx hy

theorem residualWord_square_one (M : Model n A) {a : A}
    (ha : square M.mul a = M.one) (conjugators : List A) :
    square M.mul (residualWord M.groupLaws a conjugators) = M.one := by
  induction conjugators generalizing a with
  | nil => exact ha
  | cons g gs ih =>
    apply ih
    have hg := M.groupLaws.conj_square_one ha g
    have he := M.groupLaws.comm_eq_square ha hg
    change square M.mul (M.groupLaws.comm a (M.groupLaws.conj a g)) = M.one
    rw [he]
    exact M.pair _ _ ha hg

theorem markedResidualWord_square_one (i : Fin n) (conjugators : List (Universal n)) :
    square mul (residualWord (canonical n).groupLaws (gen i) conjugators) = one :=
  residualWord_square_one (canonical n) ((canonical n).genSq i) conjugators

end UniversalInvolutionGroup
