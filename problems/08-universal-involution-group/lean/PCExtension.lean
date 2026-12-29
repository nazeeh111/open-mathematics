import PCSegment

/-! Adjoining an involution that acts by a prescribed automorphism. -/

namespace UniversalInvolutionGroup.PC

variable {G : GroupLaws A}

theorem Hom.comm {K : GroupLaws B} (f : Hom G K) (x y : A) :
    f.toFun (G.comm x y) = K.comm (f.toFun x) (f.toFun y) := by
  unfold GroupLaws.comm
  simp only [f.mul, f.inv]

structure Flip (G : GroupLaws A) where
  f : Hom G G
  twice : ∀ x, f.toFun (f.toFun x) = x

namespace Flip

variable (T : Flip G)

def act (b : Bool) (x : A) := if b then T.f.toFun x else x

theorem act_one (b : Bool) : T.act b G.one = G.one := by
  cases b
  · rfl
  · exact T.f.one

theorem act_mul (b : Bool) (x y : A) : T.act b (G.mul x y) = G.mul (T.act b x) (T.act b y) := by
  cases b
  · rfl
  · exact T.f.mul x y

theorem act_twice (b c : Bool) (x : A) : T.act c (T.act b x) = T.act (b ^^ c) x := by
  cases b <;> cases c <;> first | rfl | exact T.twice x

def extension : GroupLaws (Bool × A) where
  one := (false, G.one)
  mul p q := (p.1 ^^ q.1, G.mul (T.act q.1 p.2) q.2)
  inv p := (p.1, T.act p.1 (G.inv p.2))
  assoc := by
    rintro ⟨b,x⟩ ⟨c,y⟩ ⟨d,z⟩
    dsimp only
    rw [Bool.xor_assoc, T.act_mul, T.act_twice, G.assoc]
  oneMul := by
    rintro ⟨b,x⟩
    dsimp only
    rw [Bool.false_xor, T.act_one, G.oneMul]
  mulOne := by
    rintro ⟨b,x⟩
    dsimp only
    rw [Bool.xor_false, G.mulOne]
    rfl
  invMul := by
    rintro ⟨b,x⟩
    dsimp only
    rw [T.act_twice, Bool.xor_self, show T.act false (G.inv x) = G.inv x from rfl, G.invMul]
  mulInv := by
    rintro ⟨b,x⟩
    dsimp only
    rw [Bool.xor_self, ← T.act_mul, G.mulInv, T.act_one]

def includeTail : Hom G T.extension where
  toFun x := (false,x)
  one := rfl
  mul _ _ := rfl

def head (G : GroupLaws A) : Bool × A := (true,G.one)

theorem head_sq : square T.extension.mul (head G) = T.extension.one := by
  change (false, G.mul (T.f.toFun G.one) G.one) = (false,G.one)
  rw [T.f.one, G.oneMul]

theorem conj_head (x : A) :
    T.extension.conj (T.includeTail.toFun x) (head G) = T.includeTail.toFun (T.f.toFun x) := by
  unfold GroupLaws.conj
  rw [T.extension.inverse_unique (x := head G) (y := head G) T.head_sq]
  change (false, G.mul (T.f.toFun G.one) (G.mul (T.f.toFun x) G.one)) = (false,T.f.toFun x)
  rw [T.f.one, G.oneMul, G.mulOne]

theorem head_normal (x : A) :
    T.extension.mul (head G) (T.includeTail.toFun x) = (true,x) := by
  change (true,G.mul G.one x) = (true,x)
  rw [G.oneMul]

variable {K : GroupLaws B} (h : Hom G K) (z : B)

def extend (hz : square K.mul z = K.one)
    (link : ∀ x, h.toFun (T.f.toFun x) = K.conj (h.toFun x) z) :
    Hom T.extension K where
  toFun p := if p.1 then K.mul z (h.toFun p.2) else h.toFun p.2
  one := h.one
  mul := by
    have move (x : A) : K.mul z (h.toFun (T.f.toFun x)) = K.mul (h.toFun x) z := by
      rw [link]
      unfold GroupLaws.conj
      rw [← K.assoc, K.mulInv, K.oneMul]
    rintro ⟨b,x⟩ ⟨c,y⟩
    cases b <;> cases c
    · exact h.mul x y
    · change K.mul z (h.toFun (G.mul (T.f.toFun x) y)) = K.mul (h.toFun x) (K.mul z (h.toFun y))
      rw [h.mul, ← K.assoc, move, K.assoc]
    · change K.mul z (h.toFun (G.mul x y)) = K.mul (K.mul z (h.toFun x)) (h.toFun y)
      rw [h.mul, K.assoc]
    · change h.toFun (G.mul (T.f.toFun x) y) =
        K.mul (K.mul z (h.toFun x)) (K.mul z (h.toFun y))
      rw [h.mul, link]
      unfold GroupLaws.conj
      rw [K.inverse_unique (x := z) (y := z) hz]
      simp only [K.assoc]

theorem extend_head (hz : square K.mul z = K.one)
    (link : ∀ x, h.toFun (T.f.toFun x) = K.conj (h.toFun x) z) :
    (T.extend h z hz link).toFun (head G) = z := by
  change K.mul z (h.toFun G.one) = z
  rw [h.one, K.mulOne]

theorem extend_tail (hz : square K.mul z = K.one)
    (link : ∀ x, h.toFun (T.f.toFun x) = K.conj (h.toFun x) z) (x : A) :
    (T.extend h z hz link).toFun (T.includeTail.toFun x) = h.toFun x := rfl

end Flip
end UniversalInvolutionGroup.PC
