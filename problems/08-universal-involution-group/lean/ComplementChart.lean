import SmallComplement
import ComplementCode
import HyperRules

namespace UniversalInvolutionGroup.ColourDescent.Small

open Atom
local infixl:65 " ⋆ " => Atom.k

abbrev Q := reduction.G
abbrev image (x : Atom) := reduction.π x.val
abbrev point (i : Mark) (j : Comark) := Atom.mark (rest i j)

theorem image_sq (x : Atom) : square Q.mul (image x) = Q.one := congrArg reduction.π x.sq

theorem image_c {x y : Atom} (h : x ⋆ y = e) : Q.Commutes (image x) (image y) :=
  commute_lifted (zero_iff.mp h)

theorem image_h {x y : Atom} (h : H (x ⋆ y)) : Q.Commutes (image x) (image y) :=
  Q.comm_eq_one_iff.mp ((U.kernel _).mpr h)

theorem generate_marks {a b c d : Mark}
    (h : ∀ j : Mark, j = a ∨ j = b ∨ j = c ∨ j = d) :
    Generates (gen a) (gen b) (gen c) (gen d) := by
  intro S hs ha hb hc hd
  have allm (j : Mark) : S (gen j) := by
    rcases h j with e | e | e | e <;> rw [e] <;> assumption
  exact induction_on_marks S hs.one (fun _ j hx => hs.mul hx (allm j))

theorem shared_marks (seed : Seed) (i : Mark) (j l r : Comark)
    (h : ∀ m : Mark, m = rest i j ∨ m = rest i l ∨ m = rest i r ∨ m = i) :
    H ((point i j ⋆ point i l) ⋆ (point i j ⋆ point i r)) :=
  seed_substitution seed (M.genSq _) (M.genSq _) (M.genSq _) (M.genSq _) (generate_marks h)

structure Centre (u x y z : Atom) : Prop where
  a : Q.Commutes (image u) (image x)
  b : Q.Commutes (image u) (image y)
  c : Q.Commutes (image u) (image z)

theorem triple {x y z : Atom}
    (hx : H ((x ⋆ y) ⋆ (x ⋆ z))) (hy : H ((y ⋆ x) ⋆ (y ⋆ z))) :
    Centre (x ⋆ y ⋆ z) x y z := by
  rw [nest] at hx hy
  rw [sym y x] at hy
  exact ⟨image_h hx, image_h hy, image_c (rep_r _ _)⟩

theorem jacobi (x y z : Atom) (hu : Centre (x ⋆ y ⋆ z) x y z)
    (hv : Centre (x ⋆ z ⋆ y) x z y) (hw : Centre (y ⋆ z ⋆ x) y z x) :
    Q.comm (image (x ⋆ y)) (image z) = Q.mul (image (x ⋆ z ⋆ y)) (image (y ⋆ z ⋆ x)) := by
  have inv (s : Atom) : Q.inv (image s) = image s :=
    Q.inverse_unique (x := image s) (y := image s) (image_sq s)
  have h := Q.hall_witt (image x) (image y) (image z)
  rw [inv x, inv y, inv z] at h
  change Q.mul (Q.conj (image (x ⋆ y ⋆ z)) (image y)) (Q.mul
    (Q.conj (image (y ⋆ z ⋆ x)) (image z)) (Q.conj (image (z ⋆ x ⋆ y)) (image x))) = Q.one at h
  rw [sym z x, Q.conjugate_fixed hu.b, Q.conjugate_fixed hw.b, Q.conjugate_fixed hv.a] at h
  have e := Q.inverse_unique h
  rw [inv (x ⋆ y ⋆ z)] at e
  have commute : Q.Commutes (image (y ⋆ z ⋆ x)) (image (x ⋆ z ⋆ y)) :=
    Q.commutes_bracket (Q.commutes_bracket hw.c hw.b) hw.a
  exact e.trans commute

def build (x y z : Atom) (hx : H ((x ⋆ y) ⋆ (x ⋆ z))) (hy : H ((y ⋆ x) ⋆ (y ⋆ z)))
    (hz : H ((z ⋆ x) ⋆ (z ⋆ y))) : Chart Q := by
  have hx' : H ((x ⋆ z) ⋆ (x ⋆ y)) := lift_eq (sym _ _) hx
  have hy' : H ((y ⋆ z) ⋆ (y ⋆ x)) := lift_eq (sym _ _) hy
  have hz' : H ((z ⋆ y) ⋆ (z ⋆ x)) := lift_eq (sym _ _) hz
  have hu := triple hx hy
  have hv := triple hx' hz
  have hw := triple hy' hz'
  have vP := Q.commutes_bracket hv.a hv.c
  have vQ := Q.commutes_bracket hv.a hv.b
  have vR := Q.commutes_bracket hv.c hv.b
  have wP := Q.commutes_bracket hw.c hw.a
  have wQ := Q.commutes_bracket hw.c hw.b
  have wR := Q.commutes_bracket hw.a hw.b
  have wV := Q.commutes_bracket wQ hw.a
  have hqp : H ((x ⋆ z) ⋆ (x ⋆ y)) := hx'
  have hrp : H ((y ⋆ z) ⋆ (x ⋆ y)) := by rwa [sym x y]
  have hrq : H ((y ⋆ z) ⋆ (x ⋆ z)) := by rwa [sym x z, sym y z]
  exact {
    x := image x, y := image y, z := image z
    p := image (x ⋆ y), q := image (x ⋆ z), r := image (y ⋆ z)
    v := image (x ⋆ z ⋆ y), w := image (y ⋆ z ⋆ x)
    sx := image_sq x, sy := image_sq y, sz := image_sq z
    sp := image_sq _, sq := image_sq _, sr := image_sq _, sv := image_sq _, sw := image_sq _
    yx := congrArg image (sym y x)
    zx := congrArg image (sym z x)
    zy := congrArg image (sym z y)
    px := image_c (rep_l _ _), py := image_c (rep_r _ _)
    pz := jacobi x y z hu hv hw
    qx := image_c (rep_l _ _), qy := rfl, qz := image_c (rep_r _ _), qp := image_h hqp
    rx := rfl, ry := image_c (rep_l _ _), rz := image_c (rep_r _ _)
    rp := image_h hrp, rq := image_h hrq
    vx := hv.a, vy := hv.c, vz := hv.b, vp := vP, vq := vQ, vr := vR
    wx := hw.c, wy := hw.a, wz := hw.b, wp := wP, wq := wQ, wr := wR, wv := wV
  }

def chart (seed : Seed) (i : Mark) : Chart Q :=
  build (point i 0) (point i 1) (point i 2)
    (shared_marks seed i 0 1 2 ((by decide : ∀ j k : Mark, k = rest j 0 ∨ k = rest j 1 ∨
      k = rest j 2 ∨ k = j) i))
    (shared_marks seed i 1 0 2 ((by decide : ∀ j k : Mark, k = rest j 1 ∨ k = rest j 0 ∨
      k = rest j 2 ∨ k = j) i))
    (shared_marks seed i 2 0 1 ((by decide : ∀ j k : Mark, k = rest j 2 ∨ k = rest j 0 ∨
      k = rest j 1 ∨ k = j) i))

theorem chart_letter (seed : Seed) (i : Mark) (j : Comark) :
    (chart seed i).letter j = projected i (gen j) := by
  match j with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

theorem projected_mul (i : Mark) (x y : Three) :
    projected i (mul x y) = Q.mul (projected i x) (projected i y) := by
  unfold projected
  rw [embed_mul, reduction.mapMul]

theorem encode (seed : Seed) (i : Mark) (x : Three) :
    ∃ c, projected i x = (chart seed i).eval c ∧ basis.p x = Code.par c := by
  refine induction_on_marks (fun x => ∃ c, projected i x = (chart seed i).eval c ∧
    basis.p x = Code.par c) ?_ ?_ x
  · exact ⟨Code.origin, rfl, rfl⟩
  · rintro y j ⟨c, hc, hp⟩
    refine ⟨c.step j, ?_, ?_⟩
    · rw [projected_mul, hc, ← chart_letter seed i j, Chart.move]
    · rw [basis.p_mul, hp, basis.p_gen, Code.par_step]

end UniversalInvolutionGroup.ColourDescent.Small
