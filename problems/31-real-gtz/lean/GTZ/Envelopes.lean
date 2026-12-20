import GTZ.Plane
import GTZ.Algebra

/-! Linear inequalities in signed minors and their squares.
Only certificates use dyadic endpoints. The point remains arbitrary and real. -/
namespace GTZ.Cert
open Pack
set_option maxHeartbeats 1800000

def D : ℤ := 1048576

structure Domain where
  lo : Index → ℤ
  hi : Index → ℤ
  yes : Index → Bool
  no : Index → Bool

structure Holds (x : Domain) (p : Vector20) : Prop where
  lo : ∀ i, (x.lo i : ℝ) ≤ D * p i
  hi : ∀ i, (D : ℝ) * p i ≤ x.hi i
  yes : ∀ i, x.yes i = true → scoreAt (squares p) i ≤ 0
  no : ∀ i, x.no i = true →
    (10 * squares p i ≤ nearSum (squares p) i ∧
    25 * squares p i ≤ nearSum (squares p) (opp i)) ∧ 0 ≤ scoreAt (squares p) i

def Valid (p : Vector20) (c : Code) := ∃ t : ℝ, Rep (weight p) c t ∧ 0 ≤ t

variable {x : Domain} {p : Vector20}

theorem unit_code (hc : Coordinates p) : Rep (weight p) (Q 0) 1 := by
  simpa only [squares,hc.one,one_pow] using repQ p 0

def line (i : Index) (v : ℤ) := ((P i).mul D).sub ((Q 0).mul v)

theorem line_rep (hc : Coordinates p) (i : Index) (v : ℤ) :
    Rep (weight p) (line i v) ((D:ℝ) * p i - v) := by
  simpa only [one_mul,mul_comm (p i)] using ((repP hc i).mul D).sub ((unit_code hc).mul v)

def squareLine (i : Index) (v w : ℤ) :=
  (((Q i).mul (D*D)).sub ((P i).mul (D*(v+w)))).add ((Q 0).mul (v*w))

theorem square_rep (hc : Coordinates p) (i : Index) (v w : ℤ) :
    Rep (weight p) (squareLine i v w) (((D:ℝ) * p i - v) * (D * p i - w)) := by
  have h := (((repQ p i).mul (D*D)).sub ((repP hc i).mul (D*(v+w)))).add
    ((unit_code hc).mul (v*w))
  simp only [Int.cast_mul,Int.cast_add,squares] at h
  convert h using 1
  ring

def sec (x : Domain) (i : Index) := zero.sub (squareLine i (x.lo i) (x.hi i))
def tan (i : Index) (v : ℤ) := squareLine i v v

theorem sec_valid (hc : Coordinates p) (hx : Holds x p) (i : Index) : Valid p (sec x i) :=
  ⟨_, (rep_zero _).sub (square_rep hc i (x.lo i) (x.hi i)),
    sub_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hx.lo i))
      (sub_nonpos.mpr (hx.hi i)))⟩

theorem tan_valid (hc : Coordinates p) (i : Index) (v : ℤ) : Valid p (tan i v) :=
  ⟨_,square_rep hc i v v,mul_self_nonneg _⟩

def corner (x : Domain) (i : Index) (t : Bool) := if t then x.hi i else x.lo i

def plane (x : Domain) (i j : Index) (up t : Bool) :=
  let u := corner x i t
  let v := corner x j (if up then !t else t)
  (((P j).mul (u*D)).add ((P i).mul (v*D))).sub ((Q 0).mul (u*v))

noncomputable def approx (x : Domain) (p : Vector20) (i j : Index) (up t : Bool) : ℝ :=
  let u : ℝ := corner x i t
  let v : ℝ := corner x j (if up then !t else t)
  p j * (u * D) + p i * (v * D) - u*v

theorem plane_rep (hc : Coordinates p) (x : Domain) (i j : Index) (up t : Bool) :
    Rep (weight p) (plane x i j up t) (approx x p i j up t) := by
  simpa only [plane,approx,Int.cast_mul,one_mul] using
    (((repP hc j).mul (corner x i t*D)).add
      ((repP hc i).mul (corner x j (if up then !t else t)*D))).sub
      ((unit_code hc).mul (corner x i t*corner x j (if up then !t else t)))

theorem lower (hx : Holds x p) (i j : Index) (t : Bool) :
    approx x p i j false t ≤ (D:ℝ)^2 * (p i*p j) := by
  cases t <;> simp only [approx,corner,Bool.false_eq_true,if_false,if_true]
  · linarith only [mul_nonneg (sub_nonneg.mpr (hx.lo i)) (sub_nonneg.mpr (hx.lo j))]
  · linarith only [mul_nonneg (sub_nonneg.mpr (hx.hi i)) (sub_nonneg.mpr (hx.hi j))]

theorem upper (hx : Holds x p) (i j : Index) (t : Bool) :
    (D:ℝ)^2 * (p i*p j) ≤ approx x p i j true t := by
  cases t <;> simp only [approx,corner,Bool.false_eq_true,if_false,if_true,Bool.not_false,Bool.not_true]
  · linarith only [mul_nonneg (sub_nonneg.mpr (hx.lo i)) (sub_nonneg.mpr (hx.hi j))]
  · linarith only [mul_nonneg (sub_nonneg.mpr (hx.hi i)) (sub_nonneg.mpr (hx.lo j))]

def cofrule (k : Fin 9) := rules ⟨k.val,by omega⟩

theorem cof_eq (hc : Coordinates p) (k : Fin 9) :
    let z := cofrule k
    p z.g = p z.a*p z.b - p z.c*p z.d := by
  fin_cases k
  · exact hc.c11
  · exact hc.c12
  · exact hc.c13
  · exact hc.c21
  · exact hc.c22
  · exact hc.c23
  · exact hc.c31
  · exact hc.c32
  · exact hc.c33

def cofPlane (x : Domain) (k : Fin 9) (h t u : Bool) :=
  let z := cofrule k
  let a := (plane x z.a z.b h t).sub (plane x z.c z.d (!h) u)
  let b := (P z.g).mul (D*D)
  if h then a.sub b else b.sub a

theorem cof_valid (hc : Coordinates p) (hx : Holds x p) (k : Fin 9) (h t u : Bool) :
    Valid p (cofPlane x k h t u) := by
  let z := cofrule k
  have he : p z.g = p z.a*p z.b - p z.c*p z.d := cof_eq hc k
  have hp := (repP hc z.g).mul (D*D)
  cases h
  · refine ⟨_, hp.sub ((plane_rep hc x z.a z.b false t).sub
      (plane_rep hc x z.c z.d true u)), ?_⟩
    rw [Int.cast_mul,he]
    linarith only [lower hx z.a z.b t,upper hx z.c z.d u]
  · refine ⟨_, ((plane_rep hc x z.a z.b true t).sub
      (plane_rep hc x z.c z.d false u)).sub hp, ?_⟩
    rw [Int.cast_mul,he]
    linarith only [upper hx z.a z.b t,lower hx z.c z.d u]

def trio : Fin 3 → Index × Index × Index := ![(1,2,3),(4,5,6),(7,8,9)]

theorem expansion (hc : Coordinates p) (k : Fin 3) :
    let (a,b,c) := trio k
    p 10 = p a*p (opp a) + p b*p (opp b) + p c*p (opp c) := by
  fin_cases k
  · exact hc.det
  · exact Grid.middle_expansion hc
  · exact hc.last

def detPlane (x : Domain) (k : Fin 3) (h t u v : Bool) :=
  let (a,b,c) := trio k
  let w := ((plane x a (opp a) h t).add (plane x b (opp b) h u)).add
    (plane x c (opp c) h v)
  let z := (P 10).mul (D*D)
  if h then w.sub z else z.sub w

theorem det_valid (hc : Coordinates p) (hx : Holds x p) (k : Fin 3) (h t u v : Bool) :
    Valid p (detPlane x k h t u v) := by
  have he := expansion hc k
  unfold detPlane
  obtain ⟨a,b,c,e⟩ : ∃ a b c, trio k = (a,b,c) := ⟨_,_,_,rfl⟩
  rw [e] at he ⊢
  dsimp only at he ⊢
  have hp := (repP hc 10).mul (D*D)
  cases h
  · refine ⟨_, hp.sub (((plane_rep hc x a (opp a) false t).add
      (plane_rep hc x b (opp b) false u)).add (plane_rep hc x c (opp c) false v)), ?_⟩
    rw [Int.cast_mul,he]
    linarith only [lower hx a (opp a) t,lower hx b (opp b) u,lower hx c (opp c) v]
  · refine ⟨_, (((plane_rep hc x a (opp a) true t).add
      (plane_rep hc x b (opp b) true u)).add (plane_rep hc x c (opp c) true v)).sub hp, ?_⟩
    rw [Int.cast_mul,he]
    linarith only [upper hx a (opp a) t,upper hx b (opp b) u,upper hx c (opp c) v]

end GTZ.Cert
