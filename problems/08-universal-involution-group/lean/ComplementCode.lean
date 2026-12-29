import FiniteCollection

/-!
Collection in the image of a three-mark complement. The ordered
coordinates are x,y,z,[x,y],[x,z],[y,z],[[x,z],y],[[y,z],x].
They are an upper cover. Equality of coordinates is never inferred
from equality in a group image.
-/

namespace UniversalInvolutionGroup.ColourDescent.Small

structure Code where
  a : Bool
  b : Bool
  c : Bool
  p : Bool
  q : Bool
  r : Bool
  v : Bool
  w : Bool
deriving DecidableEq, Repr

def Code.origin : Code := ⟨false,false,false,false,false,false,false,false⟩

def Code.step (u : Code) : Fin 3 → Code
  | 0 => ⟨!u.a, u.b, u.c, u.p ^^ u.b, u.q ^^ u.c, u.r,
          u.v ^^ (u.b && u.c), u.w ^^ u.r ^^ (u.b && u.c)⟩
  | 1 => ⟨u.a, !u.b, u.c, u.p, u.q, u.r ^^ u.c, u.v ^^ u.q, u.w⟩
  | 2 => ⟨u.a, u.b, !u.c, u.p, u.q, u.r, u.v ^^ u.p, u.w ^^ u.p⟩

def Code.par (u : Code) : Nat :=
  (if u.a then 1 else 0) ^^^ (if u.b then 2 else 0) ^^^ (if u.c then 4 else 0)

theorem Code.par_step (u : Code) (i : Fin 3) : (u.step i).par = u.par ^^^ 2 ^ i.val := by
  have h : ∀ a b c : Bool, ∀ j : Fin 3,
      let t : Code := ⟨a,b,c,false,false,false,false,false⟩
      (t.step j).par = t.par ^^^ 2 ^ j.val := by decide
  match i with
  | 0 => exact h u.a u.b u.c 0
  | 1 => exact h u.a u.b u.c 1
  | 2 => exact h u.a u.b u.c 2

structure Chart (G : GroupLaws A) where
  x : A
  y : A
  z : A
  p : A
  q : A
  r : A
  v : A
  w : A
  sx : square G.mul x = G.one
  sy : square G.mul y = G.one
  sz : square G.mul z = G.one
  sp : square G.mul p = G.one
  sq : square G.mul q = G.one
  sr : square G.mul r = G.one
  sv : square G.mul v = G.one
  sw : square G.mul w = G.one
  yx : G.comm y x = p
  zx : G.comm z x = q
  zy : G.comm z y = r
  px : G.Commutes p x
  py : G.Commutes p y
  pz : G.comm p z = G.mul v w
  qx : G.Commutes q x
  qy : G.comm q y = v
  qz : G.Commutes q z
  qp : G.Commutes q p
  rx : G.comm r x = w
  ry : G.Commutes r y
  rz : G.Commutes r z
  rp : G.Commutes r p
  rq : G.Commutes r q
  vx : G.Commutes v x
  vy : G.Commutes v y
  vz : G.Commutes v z
  vp : G.Commutes v p
  vq : G.Commutes v q
  vr : G.Commutes v r
  wx : G.Commutes w x
  wy : G.Commutes w y
  wz : G.Commutes w z
  wp : G.Commutes w p
  wq : G.Commutes w q
  wr : G.Commutes w r
  wv : G.Commutes w v

namespace Chart

variable (G : GroupLaws A)
local infixr:70 " * " => G.mul

def bit (x : A) (a : Bool) (t : A) : A := if a then x*t else t

theorem bit_append (x : A) (a : Bool) (t u : A) :
    bit G x a t * u = bit G x a (t*u) := by
  cases a
  · rfl
  · exact G.assoc _ _ _

theorem fold {x : A} (hx : square G.mul x = G.one) (a b : Bool) (t : A) :
    bit G x a (bit G x b t) = bit G x (a ^^ b) t := by
  cases a <;> cases b <;> first | rfl | skip
  change x*x*t = t
  rw [← G.assoc, show x*x = G.one from hx, G.oneMul]

theorem commute {x y : A} (h : G.Commutes x y) (a b : Bool) (t : A) :
    bit G x a (bit G y b t) = bit G y b (bit G x a t) := by
  cases a <;> cases b <;> first | rfl | skip
  change x*y*t = y*x*t
  rw [← G.assoc, show x*y = y*x from h, G.assoc]

theorem pass {x y z : A} (h : G.comm x y = z) (a b : Bool) (t : A) :
    bit G x a (bit G y b t) = bit G y b (bit G x a (bit G z (a && b) t)) := by
  cases a <;> cases b <;> first | rfl | skip
  change x*y*t = y*x*z*t
  rw [← G.assoc, G.interchange x y, h, G.assoc, G.assoc]

theorem pass₂ {x y z u : A} (h : G.comm x y = z*u) (a b : Bool) (t : A) :
    bit G x a (bit G y b t) = bit G y b (bit G x a (bit G z (a && b) (bit G u (a && b) t))) := by
  cases a <;> cases b <;> first | rfl | skip
  change x*y*t = y*x*z*u*t
  rw [← G.assoc, G.interchange x y, h, G.assoc, G.assoc, G.assoc]

variable {G} (T : Chart G)

def evalTail (c : Code) (t : A) : A :=
  bit G T.x c.a (bit G T.y c.b (bit G T.z c.c (bit G T.p c.p
    (bit G T.q c.q (bit G T.r c.r (bit G T.v c.v (bit G T.w c.w t)))))))

def eval (c : Code) := T.evalTail c G.one

def letter : Fin 3 → A
  | 0 => T.x
  | 1 => T.y
  | 2 => T.z

theorem origin : T.eval Code.origin = G.one := rfl

theorem append (c : Code) (u : A) : T.eval c * u = T.evalTail c u := by
  unfold eval evalTail
  simp only [bit_append, G.oneMul]

theorem move (c : Code) (j : Fin 3) : T.eval c * T.letter j = T.eval (c.step j) := by
  rw [T.append]
  unfold eval evalTail
  match j with
  | 0 =>
    rw [show T.letter 0 = bit G T.x true G.one from (G.mulOne T.x).symm]
    change bit G T.x c.a (bit G T.y c.b (bit G T.z c.c (bit G T.p c.p
      (bit G T.q c.q (bit G T.r c.r (bit G T.v c.v (bit G T.w c.w
        (bit G T.x true G.one)))))))) = _
    rw [commute G T.wx, commute G T.vx, pass G T.rx, commute G T.qx, commute G T.px,
      pass G T.zx, pass G T.yx, fold G T.sx, pass₂ G T.pz,
      commute G T.wq, commute G T.vq, commute G T.wp, commute G T.vp,
      commute G T.qp, fold G T.sp, commute G T.wq, commute G T.vq, fold G T.sq,
      commute G T.wr, commute G T.vr, commute G T.wv, commute G T.wv, fold G T.sv,
      fold G T.sw, fold G T.sw]
    simp only [Code.step, Bool.true_and, Bool.and_true, Bool.true_xor, Bool.xor_true, Bool.xor_assoc, Bool.xor_comm,
      Bool.xor_left_comm, Bool.and_comm]
  | 1 =>
    rw [show T.letter 1 = bit G T.y true G.one from (G.mulOne T.y).symm]
    change bit G T.x c.a (bit G T.y c.b (bit G T.z c.c (bit G T.p c.p
      (bit G T.q c.q (bit G T.r c.r (bit G T.v c.v (bit G T.w c.w
        (bit G T.y true G.one)))))))) = _
    rw [commute G T.wy, commute G T.vy, commute G T.ry, pass G T.qy, commute G T.py,
      pass G T.zy, fold G T.sy, commute G T.rp, commute G T.rq, commute G T.vr,
      fold G T.sr, fold G T.sv]
    simp only [Code.step, Bool.true_and, Bool.and_true, Bool.true_xor, Bool.xor_true, Bool.xor_comm]
  | 2 =>
    rw [show T.letter 2 = bit G T.z true G.one from (G.mulOne T.z).symm]
    change bit G T.x c.a (bit G T.y c.b (bit G T.z c.c (bit G T.p c.p
      (bit G T.q c.q (bit G T.r c.r (bit G T.v c.v (bit G T.w c.w
        (bit G T.z true G.one)))))))) = _
    rw [commute G T.wz, commute G T.vz, commute G T.rz, commute G T.qz,
      pass₂ G T.pz, fold G T.sz, commute G T.wq, commute G T.vq,
      commute G T.wr, commute G T.vr, commute G T.wv, fold G T.sv, fold G T.sw]
    simp only [Code.step, Bool.true_and, Bool.and_true, Bool.true_xor, Bool.xor_true, Bool.xor_comm]

end Chart
end UniversalInvolutionGroup.ColourDescent.Small
