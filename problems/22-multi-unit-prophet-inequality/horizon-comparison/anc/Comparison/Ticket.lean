import Comparison.Denominators
import Comparison.RootArithmetic

/-! A horizontal certificate uses the stored controls of the parent
piece. All child pieces are checked in the integer scale. The charge
polynomial is never sampled. -/
namespace Prophet58.Encounter.Wait.Integer
open Set
set_option maxHeartbeats 5200000
set_option maxRecDepth 6400

structure Grid where
  n : ℕ
  j : ℕ
  K : ℤ
  P : ℤ
  μ : ℤ
  Y : ℤ
  S : ℤ
  T : ℤ
  Z : ℤ

def Grid.E (g : Grid) := 2*g.Y*g.S
def Grid.good (g : Grid) := decide
  (0 < g.K ∧ 0 < g.P ∧ 0 ≤ g.μ ∧ 0 < g.Y ∧ 0 < g.S ∧ 0 < g.T ∧ 0 < g.Z)

structure Pin where
  u : ℤ
  v : ℤ
  d : ℤ
  root : ℤ

def Pin.good (a : Pin) (g : Grid) (t bound : ℤ) :=
  guard g.n g.Z g.S g.P g.T t 1 a.root a.u a.v &&
  guard g.n g.Z g.S 1 g.T t 0 bound a.u a.d

noncomputable def Pin.slopes (a : Pin) (S : ℝ) : Slopes := ⟨a.u/S,a.v/S,a.d/S⟩

structure Ticket where
  parent : Block
  l : Pin
  r : Pin
  amount : Three
  rebate : Three
  roots : Three

def Grid.honor (g : Grid) (a r z : Three) : Bool :=
  charge g.j g.Z g.S g.E g.K g.μ a.l r.l z.l &&
  charge g.j g.Z g.S g.E g.K g.μ a.m r.m z.m &&
  charge g.j g.Z g.S g.E g.K g.μ a.r r.r z.r

def Ticket.valid (a : Ticket) (g : Grid) (t root scale : ℤ) (U V : List Block) : Bool :=
  a.l.good g t root && a.r.good g t root &&
  g.honor a.amount a.rebate a.roots &&
  check (billRay a.parent a.l.u a.r.u 1 a.amount) U &&
  check (billRay a.parent a.l.d a.r.d 1 ⟨0,0,0⟩) U &&
  check (raiseBlock scale (billRay a.parent a.l.v a.r.v g.P (reverse a.rebate))) V

structure Units (g : Grid) : Prop where
  kp : 0 < (g.K:ℝ)
  pp : 0 < (g.P:ℝ)
  mp : 0 ≤ (g.μ:ℝ)
  yp : 0 < (g.Y:ℝ)
  sp : 0 < (g.S:ℝ)
  tp : 0 < (g.T:ℝ)
  zp : 0 < (g.Z:ℝ)

variable {g : Grid} {t root scale : ℤ} {U V : List Block}
  {x : Pin} {a : Ticket} {W H : ℝ → ℝ}

theorem units (h : g.good = true) : Units g := by
  rw [Grid.good,decide_eq_true_eq] at h
  obtain ⟨a,b,c,d,e,f,k⟩ := h
  exact ⟨by exact_mod_cast a,by exact_mod_cast b,by exact_mod_cast c,
    by exact_mod_cast d,by exact_mod_cast e,by exact_mod_cast f,by exact_mod_cast k⟩

theorem Pin.cast (p : Units g) (h : x.good g t root = true) :
    (x.slopes g.S).check (g.n+1) (t/g.T) g.P 1 := by
  rw [Pin.good,Bool.and_eq_true] at h
  constructor
  · simpa only [Pin.slopes,Int.cast_one] using guard_sound p.zp p.sp p.pp p.tp h.1
  · simpa only [Pin.slopes,Int.cast_zero,zero_div] using
      guard_sound p.zp p.sp (by norm_num : (0:ℝ) < ((1:ℤ):ℝ)) p.tp h.2

theorem Grid.honor_cast {a b z : Three} (p : Units g)
    (h : g.honor a b z = true) :
    Paid g.j g.K (g.μ/g.S) (a.real (2*g.Y*g.S)) (b.real (2*g.Y*g.S)) := by
  simp only [Grid.honor,Bool.and_eq_true] at h
  have e : (g.E:ℝ)=2*g.Y*g.S := by unfold Grid.E;push_cast;rfl
  have l : 0 < (g.E:ℝ) := by
    rw [e];exact mul_pos (mul_pos (by norm_num) p.yp) p.sp
  rw [← e]
  exact ⟨price_sound p.zp p.sp l p.mp h.1.1,
    price_sound p.zp p.sp l p.mp h.1.2,price_sound p.zp p.sp l p.mp h.2⟩

/-- The two lists may have different subdivisions and denominators.
Only their ordinates have to bound the indicated profiles. -/
structure Walls (g : Grid) (scale : ℤ) (U V : List Block) (W H : ℝ → ℝ) : Prop where
  pos : 0 < scale
  top : represent (U.map fun u => u.piece g.Y g.S) W
  right : represent (V.map fun v => v.piece g.Y (scale*g.S:ℝ)) (fun z => g.P*W z-H z)

theorem Ticket.cross (p : Units g) (f : Walls g scale U V W H)
    (h : a.valid g t root scale U V = true)
    (w : ∀ i ∈ Icc (0:ℝ) 1,
      (a.parent.piece g.Y g.S).data.atPoint i ≤
        W (lerp (a.parent.piece g.Y g.S).lo (a.parent.piece g.Y g.S).hi i)) :
    Cross (g.n+1) g.j g.K g.P 1 (g.μ/g.S) (t/g.T) W H (a.parent.piece g.Y g.S)
      (a.l.slopes g.S) (a.r.slopes g.S)
      (a.amount.real (2*g.Y*g.S)) (a.rebate.real (2*g.Y*g.S)) := by
  simp only [Ticket.valid,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨l,r⟩,d⟩,a₀⟩,a₁⟩,a₂⟩ := h
  refine ⟨Pin.cast p l,Pin.cast p r,w,?_,?_,?_,Grid.honor_cast p d⟩
  · have k := check_sound p.yp p.sp f.top a₀
    rw [billRay_eq p.yp p.sp,Int.cast_one] at k
    exact k
  · have ep := (Int.cast_pos (R:=ℝ)).mpr f.pos
    have k := check_sound p.yp (mul_pos ep p.sp) f.right a₂
    rw [raised _ _ _ f.pos,billRay_eq p.yp p.sp,reverse_real] at k
    exact k
  have k := check_sound p.yp p.sp f.top a₁
  rw [billRay_eq p.yp p.sp,Int.cast_one] at k
  simpa only [Three.real,Int.cast_zero,zero_div,nilCost,Pin.slopes] using k

#print axioms Ticket.cross
end Prophet58.Encounter.Wait.Integer
