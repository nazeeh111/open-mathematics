import Comparison.Integral
import Comparison.CrossSection

/-! Stored levels are divided by Y and stored slopes by S.
The ordinates are divided by 2YS. Thus a mixed Bernstein coefficient
uses just one integer multiplication and no division by two. -/
namespace Prophet58.Encounter.Wait.Integer
open Set
set_option maxHeartbeats 5500000
set_option maxRecDepth 6400

structure Three where
  l : ℤ
  m : ℤ
  r : ℤ

structure Block where
  a : ℤ
  b : ℤ
  v : Three

noncomputable def Three.real (f : Three) (D : ℝ) : Controls :=
  ⟨f.l/D,f.m/D,f.r/D⟩

noncomputable def Block.piece (c : Block) (Y S : ℝ) : Piece :=
  ⟨c.a/Y,c.b/Y,c.v.real (2*Y*S)⟩

noncomputable def Block.ray (r : Block) (Y S : ℝ) : Ray :=
  ⟨r.a/S,r.b/S,r.v.real (2*Y*S)⟩

def Block.test (r c : Block) : Bool :=
  square
    (r.v.l+2*r.a*c.a-c.v.l)
    (r.v.m+(r.a+r.b)*c.a-c.v.l)
    (r.v.r+2*r.b*c.a-c.v.l)
    (r.v.l+r.a*(c.a+c.b)-c.v.m)
    (r.v.l+2*r.a*c.b-c.v.r)
    ((r.b-r.a)*(c.b-c.a))

variable {r c : Block} {Y S t x : ℝ}

set_option maxHeartbeats 8000000 in
theorem Block.bound (yp : 0 < Y) (sp : 0 < S) (ok : r.test c = true)
    (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    (c.piece Y S).data.atPoint x ≤
      (r.ray Y S).atPoint t (lerp (c.piece Y S).lo (c.piece Y S).hi x) := by
  unfold Block.test at ok
  refine scaled (s:=2*Y*S) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ok ht hx
  all_goals
    simp only [Block.ray,Block.piece,Three.real]
    push_cast
    field_simp
    ring

def check (r : Block) (cs : List Block) : Bool :=
  cs.all (fun z => r.test z)

theorem check_sound {cs : List Block} {W : ℝ → ℝ} (yp : 0 < Y) (sp : 0 < S)
    (covered : represent (cs.map fun b => b.piece Y S) W) (h : check r cs = true) :
    (r.ray Y S).support W := by
  intro p hp x hx
  obtain ⟨a,ha,t,ht,f,b⟩ := covered x hx
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ha
  rw [check,List.all_eq_true] at h
  exact b.trans ((Block.bound yp sp (h d hd) hp ht).trans_eq (by rw [f]))

def billRay (c : Block) (u v p : ℤ) (a : Three) : Block :=
  ⟨p*u,p*v,
    ⟨p*(c.v.l-2*u*c.a)+a.l,p*(c.v.m-u*c.b-v*c.a)+a.m,p*(c.v.r-2*v*c.b)+a.r⟩⟩

theorem billRay_eq (yp : 0 < Y) (sp : 0 < S) (c : Block) (u v p : ℤ) (a : Three) :
    (billRay c u v p a).ray Y S =
      lineOn (c.piece Y S) (u/S) (v/S) p (a.real (2*Y*S)) := by
  simp only [Block.piece,Three.real,billRay,Block.ray,lineOn,Ray.mk.injEq,Controls.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals push_cast; field_simp <;> ring

def reverse (a : Three) : Three := ⟨-a.l,-a.m,-a.r⟩
theorem reverse_real (a : Three) (D : ℝ) :
    (reverse a).real D = (a.real D).neg := by
  simp [reverse,Three.real,Controls.neg,neg_div]

def raiseBlock (m : ℤ) (r : Block) : Block :=
  ⟨m*r.a,m*r.b,⟨m*r.v.l,m*r.v.m,m*r.v.r⟩⟩

theorem raised (r : Block) (Y S : ℝ) {m : ℤ} (mp : 0 < m) :
    (raiseBlock m r).ray Y (m*S) = r.ray Y S := by
  have h : (m:ℝ) ≠ 0 := (Int.cast_pos.mpr mp).ne'
  simp only [raiseBlock,Block.ray,Three.real,Int.cast_mul,Ray.mk.injEq,Controls.mk.injEq]
  simp only [show 2*Y*(m*S)=(m:ℝ)*(2*Y*S) by ring,mul_div_mul_left _ _ h,
    and_self]

#print axioms Block.bound
#print axioms billRay_eq
end Prophet58.Encounter.Wait.Integer
